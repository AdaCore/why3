open Why3

module Blake = Stdlib.Digest.BLAKE256

let cache_format = "gnatwhy3-report-v1"

type t = { client : Gnat_cache_client.t; key : string }

exception Uncacheable

(* Encode each field with explicit boundaries, including empty fields. File
   digests keep the final key buffer small even for large installed resources. *)
let field b name value =
  Printf.bprintf b "%d:%s%d:%s" (String.length name) name (String.length value) value

let file b name path = field b name (Blake.file path)

let exists path =
  try ignore (Unix.stat path); true with
  | Unix.Unix_error (Unix.ENOENT, _, _) -> false

(* Relative names and sorted traversal make a resource tree independent of
   its installation prefix. Detect symlink cycles rather than recursing forever. *)
let tree b name root =
  let rec visit ancestors relative path =
    let stat = Unix.stat path in
    match stat.Unix.st_kind with
    | Unix.S_DIR ->
        let identity = stat.Unix.st_dev, stat.Unix.st_ino in
        if List.length ancestors >= 128 ||
           (stat.Unix.st_ino <> 0 && List.mem identity ancestors)
        then raise Uncacheable;
        field b (name ^ ".directory") relative;
        let names = Array.to_list (Sys.readdir path) |> List.sort String.compare in
        List.iter (fun child ->
          visit (identity :: ancestors) (Filename.concat relative child)
            (Filename.concat path child)) names
    | Unix.S_REG ->
        field b (name ^ ".file") relative;
        file b name path
    | _ -> raise Uncacheable
  in
  let present = exists root in
  field b (name ^ ".present") (string_of_bool present);
  if present then visit [] "" root

let executable b =
  let rec resolve links path =
    if links = 0 then raise Uncacheable;
    if (Unix.lstat path).Unix.st_kind = Unix.S_LNK then
      let target = Unix.readlink path in
      resolve (links - 1)
        (if Filename.is_relative target then Filename.concat (Filename.dirname path) target
         else target)
    else path
  in
  let binary = resolve 40 Sys.executable_name in
  let sidecar =
    if Sys.win32 && Filename.check_suffix binary ".exe" then
      Filename.chop_extension binary ^ ".hash"
    else binary ^ ".hash"
  in
  if exists sidecar then file b "executable.sidecar" sidecar
  else file b "executable.binary" binary

let selected_provers () =
  let provers = Gnat_config.provers @ Option.to_list Gnat_config.prover_ce @
    Option.to_list Gnat_config.prover_warn in
  match Gnat_config.giant_step_rac, Gnat_config.rac_prover with
  | true, Some name ->
      let p = Whyconf.filter_one_prover Gnat_config.config
        (Whyconf.mk_filter_prover name) in
      p.Whyconf.prover :: provers
  | _ -> provers

let key () =
  let b = Buffer.create 4096 in
  field b "format" cache_format;
  executable b;
  field b "configuration" (Gnat_config.cache_parameters ());
  file b "input" Gnat_config.filename;
  List.iter (file b "configuration-file") Gnat_config.cache_config_files;
  List.iter (tree b "library") (Env.get_loadpath Gnat_config.env);
  let main = Whyconf.get_main Gnat_config.config in
  (* The installed plug-ins are assumed to match the GNATWhy3 executable.
     Hash all shipped drivers, including unused files and import fragments.
     Custom drivers outside this directory are not tracked. *)
  tree b "drivers" (Filename.concat (Whyconf.datadir main) "drivers");
  (* Session reuse can change the report. For runs that can load a saved
     session, an empty field denotes a missing session XML file. *)
  if not Gnat_config.force then begin
    let path = Gnat_config.session_file in
    field b "why3session.xml" (if exists path then Blake.file path else "")
  end;
  cache_format ^ "-" ^ Blake.to_hex (Blake.string (Buffer.contents b))

let create client =
  try
    let provers = selected_provers () in
    if List.exists (fun p ->
      (Whyconf.get_prover_config Gnat_config.config p).Whyconf.interactive) provers
    then None
    else Some { client; key = key () }
  with
  | Uncacheable | Sys_error _ | Unix.Unix_error _ | Not_found
  | Whyconf.ProverNotFound _ | Whyconf.ProverAmbiguity _ -> None

(* Include the key so a report stored under the wrong key is a cache miss. *)
let checksum key text = Blake.string (key ^ "\n" ^ text)

let get ~warn { client; key } =
  match Gnat_cache_client.get ~warn client key with
  | Some value when String.length value >= Blake.hash_length ->
      let text = String.sub value Blake.hash_length
        (String.length value - Blake.hash_length) in
      if String.starts_with ~prefix:(checksum key text) value then
        Some (Gnat_cache_client.source client, text)
      else None
  | _ -> None

let set { client; key } text =
  Gnat_cache_client.set client key (checksum key text ^ text)
