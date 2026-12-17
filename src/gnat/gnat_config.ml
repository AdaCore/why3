open Why3
open Wstdlib
open Whyconf

type proof_mode =
    Progressive
  | No_WP
  | All_Split
  | Per_Path
  | Per_Check

let builtin_provers = ["altergo"; "colibri"; "cvc5"; "z3"]

let is_builtin_prover =
  let builtin_provers_set =
    List.fold_left (fun acc x -> Sstr.add x acc) Sstr.empty builtin_provers in
  (fun s ->
    let s = String.lowercase_ascii s in
    Sstr.mem s builtin_provers_set)

let () = Gnat_util.set_debug_flags_gnatprove ()

let opt_entity : int option ref = ref None
let opt_timeout : int option ref = ref None
let opt_memlimit : int option ref = ref None
let opt_ce_timeout : int option ref = ref None
let opt_warn_timeout : int ref = ref 1
let opt_steps : int option ref = ref None
let opt_ce_steps : int option ref = ref None
let opt_debug = ref false
let opt_debug_save_vcs = ref false
let opt_benchmark_export = ref None
let opt_debug_prover_errors = ref false
let opt_force = ref false
let opt_proof_mode = ref Progressive
let opt_lazy = ref true
let opt_filename : string option ref = ref None
let opt_parallel = ref 1
let opt_stagger_ms = ref 0
let opt_stagger_window : int option ref = ref None
let opt_prover : string option ref = ref None
let opt_proof_dir : string option ref = ref None
let opt_ce_mode = ref false
let opt_ce_prover = ref "cvc5_ce"
let opt_warn_prover = ref None
let opt_giant_step_rac : bool ref = ref false
let opt_rac_timelimit = ref (Some 120)
let opt_rac_prover = ref (Some "cvc5")
let opt_logging = ref false

let opt_limit_line : Gnat_expl.limit_mode option ref = ref None
let opt_limit_lines : string ref = ref ""
let opt_limit_region : Gnat_loc.region option ref = ref None
let opt_socket_name : string ref = ref (match Sys.getenv_opt "GNATPROVE_SOCKET" with | Some s -> s | None -> "")
let opt_standalone = ref false
let opt_replay = ref false

let opt_prepare_shared = ref false

let opt_why3_conf_file : string option ref = ref None
let opt_cache : string option ref = ref None

let set_why3_conf s =
  if s != "" then
    opt_why3_conf_file := Some s

let set_ce_mode s =
  if s = "on" then opt_ce_mode := true
  else if s = "off" then opt_ce_mode := false
  else
    Gnat_util.abort_with_message ~internal:true
        "argument for option --counterexample should be one of\
        (on|off)."

let set_filename s =
   if !opt_filename = None then
      opt_filename := Some s
   else
      Gnat_util.abort_with_message ~internal:true
      "Only one file name should be given."

let set_giant_step_rac = function
  | "on" -> opt_giant_step_rac := true
  | "off" -> opt_giant_step_rac := false
  | _ -> Gnat_util.abort_with_message ~internal:true
           "argument for option --giant-step-rac should be one of \
           (yes|no)."

let set_rac_prover str =
  opt_rac_prover := if str = "" then None else Some str

let set_rac_timelimit i =
  opt_rac_timelimit := if i <= 0 then None else Some i

let set_proof_mode s =
   if s = "no_wp" then
      opt_proof_mode := No_WP
   else if s = "all_split" then
      opt_proof_mode := All_Split
   else if s = "per_path" then
      opt_proof_mode := Per_Path
   else if s = "per_check" then
      opt_proof_mode := Per_Check
   else if s = "progressive" then
     opt_proof_mode := Progressive
   else
      Gnat_util.abort_with_message ~internal:true
        "argument for option --proof should be one of\
        (per_check|per_path|progressive|no_wp|all_split)."

let set_prover s =
   opt_prover := Some s

let set_timeout t =
   opt_timeout := Some t

let set_memlimit t =
   opt_memlimit := Some t

let set_ce_timeout t =
   opt_ce_timeout := Some t

let set_warn_timeout t =
   opt_warn_timeout := t

let set_warn_prover s =
   opt_warn_prover := Some s

let set_steps t =
  if t > 0 then opt_steps := Some t

let set_ce_steps t =
  if t > 0 then opt_ce_steps := Some t

let set_stagger_ms t =
  if t < 0 then
    Gnat_util.abort_with_message ~internal:true
      "argument for option --stagger-ms should be nonnegative."
  else
    opt_stagger_ms := t

let set_stagger_window t =
  if t <= 0 then
    Gnat_util.abort_with_message ~internal:true
      "argument for option --stagger-window should be positive."
  else
    opt_stagger_window := Some t

let set_socket_name s =
  opt_socket_name := s

let set_entity x =
  opt_entity := Some x

let set_proof_dir s = opt_proof_dir := Some  s

let set_limit_line s = opt_limit_line := Some (Gnat_expl.parse_line_spec s)
let set_limit_region s =
  opt_limit_region := Some (Gnat_expl.parse_region_spec s)

let usage_msg =
  "Usage: gnatwhy3 [options] file"

let print_version_info () =
  Format.printf "Why3 for gnatprove version %s@." Config.version;
  exit 0

let output_list_transforms () =
  let print_trans_desc fmt (x,r) =
    Format.fprintf fmt "@[<hov 2>%s@\n@[<hov>%a@]@]" x Pp.formatted r in
  let transforms = Server_utils.list_transforms () in
  Format.printf "@[<hov 2>Known transformations with arguments:@\n%a@]@\n@."
    (Pp.print_list Pp.newline2 print_trans_desc) transforms;
  exit 0

let show_config () =
  Format.printf "enable_ide: %s@." Config.enable_ide;
  Format.printf "enable_zip: %s@." Config.enable_zip;
  Format.printf "enable_coq_libs: %s@." Config.enable_coq_libs;
  Format.printf "enable_coq_fp_libs: %s@." Config.enable_coq_fp_libs;
  Format.printf "enable_pvs_libs: %s@." Config.enable_pvs_libs;
  Format.printf "enable_isabelle_libs: %s@." Config.enable_isabelle_libs;
  Format.printf "enable_hypothesis_selection: %s@."
    Config.enable_hypothesis_selection;
  Format.printf "enable_local: %s@." Config.enable_local;
  Format.printf "enable_relocation: %s@." Config.enable_relocation;
  exit 0

let options = Arg.align [
   "--version", Arg.Unit print_version_info,
          " Print version information and exit";
   "--show-config", Arg.Unit show_config,
          " Print configuration information and exit";
   "-t", Arg.Int set_timeout,
          " Set the timeout in seconds";
   "--timeout", Arg.Int set_timeout,
          " Set the timeout in seconds";
   "--memlimit", Arg.Int set_memlimit,
          " Set the memory limit in megabytes";
   "--ce-timeout", Arg.Int set_ce_timeout,
          " Set the timeout for counterexamples in seconds";
   "--entity", Arg.Int set_entity,
          " Set the entity for gnatwhy3";
   "--warn-timeout", Arg.Int set_warn_timeout,
          " Set the timeout for warnings in seconds (default is 1 second)";
   "--steps", Arg.Int set_steps,
       " Set the steps (default: no steps)";
   "--ce-steps", Arg.Int set_ce_steps,
       " Set the steps for counterexamples (default: no steps)";
   "-j", Arg.Set_int opt_parallel,
          " Set the number of parallel processes (default is 1)";
   "--stagger-ms", Arg.Int set_stagger_ms,
          " Set milliseconds between staggered prover launches for one goal";
   "--stagger-window", Arg.Int set_stagger_window,
          " Set maximum concurrent prover launches for one goal";
   "-f", Arg.Set opt_force,
          " Rerun VC generation and proofs, even when the result is up to date";
   "--force", Arg.Set opt_force,
          " Rerun VC generation and proofs, even when the result is up to date";
   "--proof", Arg.String set_proof_mode,
          " Set proof mode, one of \
            (then_split|no_wp|all_split|path_wp|no_split) \
          , default is then_split";
   "--prove-all", Arg.Clear opt_lazy,
          "run prover on all VCs, do not stop on first unproved one";
   "--limit-line", Arg.String set_limit_line,
          " Limit proof to a file and line, given \
           by \"file:line[:column:checkkind]\"";
   "--limit-lines", Arg.Set_string opt_limit_lines,
          "Same as --limit-line, but provide a file with one line spec per line";
   "--limit-region", Arg.String set_limit_region,
          " Limit proof to a file and range of lines, given \
           by \"file:first_line:last_line\"";
   "--list-transforms", Arg.Unit output_list_transforms,
          " Output the list of available transformations and exit";
   "--logging", Arg.Set opt_logging,
          " Enable verbose logging in .why3log files";
   "--debug-prover-errors", Arg.Set opt_debug_prover_errors,
          " Output error/crash messages from provers";
   "--prover", Arg.String set_prover,
          " Use prover given in argument instead of Alt-Ergo";
   "--replay", Arg.Set opt_replay,
          " Do not try new proofs, only replay existing proofs";
   "--socket", Arg.String set_socket_name,
          " The name of the socket to be used";
   "--debug", Arg.Tuple [Arg.Set opt_debug; Arg.Set opt_standalone],
          " Enable debug mode; also deactivates why3server";
   "--debug-why3", Arg.String (fun s -> let debug = Debug.register_flag s ~desc:"" in
                                (* Record backtrace is done in a part of Why3
                                   that is not executed by gnatwhy3: we have to
                                   do it here. *)
                                if s = "stack_trace" then
                                  Printexc.record_backtrace true;
                                Debug.set_flag debug),
          " Enable a debug flag from Why3";
   "--debug-server", Arg.Set opt_debug,
          " Enable debug mode and keep why3server activated";
   "--debug-stack-trace", Arg.Tuple [Arg.Set opt_debug;
            Arg.Unit (fun () -> Debug.set_flag Debug.stack_trace;
                                Printexc.record_backtrace true)],
          " Enable debug mode; and gives stack_trace on any exception raised";
   "--debug-save-vcs", Arg.Set opt_debug_save_vcs,
          " Save VCs files when running provers";
   "--benchmark-export", Arg.String (fun s -> opt_benchmark_export := Some s),
          " Export saved benchmark tasks for the comma-separated provers";
   "--standalone", Arg.Set opt_standalone,
          " spawn its own VC server";
   "--proof-dir", Arg.String set_proof_dir,
          " Specify directory to save session and manual proofs files";
   "--prepare-shared", Arg.Set opt_prepare_shared,
          " Build user libraries for manual provers";
   "--why3-conf", Arg.String set_why3_conf,
          " Specify additionnal configuration file";
   "--cache", Arg.String (fun s -> opt_cache := Some s),
          " Cache whole-run reports using file:<directory> or hostname:port";
   "--counterexample", Arg.String set_ce_mode,
          " on if the counterexample for unproved VC should be get, off elsewhere";
   "--giant-step-rac", Arg.String set_giant_step_rac,
          " Execute giant-step RAC for counterexample. Possible values: \
           no (disabled, by default), yes.";
   "--rac-timelimit", Arg.Int set_rac_timelimit,
          Format.asprintf "<steps> Timelimit for RAC when checking counter\
          examples (default: %a, non-positive values disable the timelimit)"
          Pp.(print_option_or_default "none" int) !opt_rac_timelimit;
   "--rac-prover", Arg.String set_rac_prover,
   " Prover to check terms in RAC when they cannot be reduced (none by default)";
   "--ce-prover", Arg.Set_string opt_ce_prover,
          " Give a specific prover for counterexamples";
   "--warn-prover", Arg.String set_warn_prover,
          " Give a specific prover for warnings"
]

let () = Arg.parse options set_filename usage_msg

let cache =
  try Option.map Gnat_cache_client.create !opt_cache with
  | Gnat_cache_client.Invalid_spec s ->
      Gnat_util.abort_with_message ~internal:false s

let cache_config_files =
  Gnat_util.gnatprove_why3conf_file :: Option.to_list !opt_why3_conf_file

let merge_opt_keep_first _ v1 v2 =
  match v1, v2 with
  | None, x -> x
  | (Some _ as x), _ -> x

let prover_merge m1 m2 =
  Mprover.merge merge_opt_keep_first m1 m2

let editor_merge me1 me2 =
  Meditor.merge merge_opt_keep_first me1 me2

let shortcut_merge s1 s2 =
  Mstr.merge merge_opt_keep_first s1 s2

let check_config_for_builtin_provers config =
  List.iter (fun prover ->
      try
        let _ = filter_one_prover config (mk_filter_prover prover) in
        Gnat_util.abort_with_message ~internal:false
          (Format.sprintf "%s attempts to redefine built-in prover %s" (Option.get !opt_why3_conf_file) prover)
      with ProverNotFound _ -> ()) builtin_provers

let computer_prover_str_list () =
  (* this is a string list of the requested provers by the user *)
  let prover_str_list =
    match !opt_prover with
    | None -> []
    | Some s ->
        Strings.split ',' s in
  (* sanitize list to rewrite alt-ergo into altergo *)
  let prover_str_list =
    List.map (fun s -> if s = "alt-ergo" then "altergo" else s) prover_str_list
  in
  (* in --prepare-shared mode, we don't care about built-in provers *)
  if !opt_prepare_shared then
    List.filter (fun x -> not (is_builtin_prover x)) prover_str_list
  else prover_str_list

let compute_base_provers config str_list =
  if str_list = [] && !opt_replay then
    let base_provers =
      Mprover.fold (fun _ v acc -> v :: acc)
        (get_provers config) [] in
    base_provers, None, None
  else try
    let filter_prover prover_string =
      filter_one_prover config (mk_filter_prover prover_string) in
    let base_provers = List.map filter_prover str_list in
    (* the prover for counterexample generation *)
    let base_prover_ce =
      if !opt_ce_mode then
        Some (filter_prover !opt_ce_prover)
      else
        None in
    (* unless specified explicitly, the prover for warnings is the first of the
       base provers *)
    let base_prover_warn =
      match !opt_warn_prover with
        | Some p -> Some (filter_prover p)
        | None   -> (if base_provers = [] then None else Some (List.hd base_provers))
    in
    base_provers, base_prover_ce, base_prover_warn
  with
  | e when Debug.test_flag Debug.stack_trace -> raise e
  | Not_found ->
    Gnat_util.abort_with_message ~internal:false
      "Default prover not installed or not configured."
  | ProverNotFound _ ->
    Gnat_util.abort_with_message ~internal:false
      "Selected prover not installed or not configured."
  | ProverAmbiguity _ ->
    Gnat_util.abort_with_message ~internal:false
      "Several provers match the selection."

(* Depending on what kinds of provers are requested, environment loading is a
 * bit different, hence we do this all together here *)

let provers, prover_ce, prover_warn, config, env =
  let prover_str_list = computer_prover_str_list () in
  (* did the user request some prover which is not shipped with SPARK? *)
  let builtin_provers_only = List.for_all is_builtin_prover prover_str_list in
  (* now load the configuration of Why3 *)
  let config =
     try
       let gnatprove_config =
         Gnat_util.get_gnatprove_config ?extra_conf_file:!opt_why3_conf_file
           (read_config (Some Gnat_util.gnatprove_why3conf_file)) in
       (* We read the user-provided why3.conf file, if any. We never use a file
          like $HOME/.why3.conf. We make sure of that by not calling
          Whyconf.read_config with a None argument. *)
       if !opt_why3_conf_file = None then gnatprove_config
       else begin
           let conf =
             Gnat_util.get_gnatprove_config ?extra_conf_file:!opt_why3_conf_file
                (read_config !opt_why3_conf_file) in
           check_config_for_builtin_provers conf;
           let provers =
             prover_merge
               (get_provers gnatprove_config)
               (get_provers conf) in
           let editors = editor_merge (get_editors gnatprove_config)
                                      (get_editors conf) in
           let shortcuts =
             shortcut_merge (get_prover_shortcuts gnatprove_config)
                            (get_prover_shortcuts conf) in
           let config =
             set_editors
               (set_provers ~shortcuts gnatprove_config provers)
               editors
           in
           config
        end
     with e when Debug.test_flag Debug.stack_trace -> raise e
     | Rc.CannotOpen (f,s) ->
       Gnat_util.abort_with_message ~internal:false
         (Format.sprintf "cannot read file %s: %s" f s)
     | ConfigFailure (_,s) ->
         (* no need to mention the file, it is already mentioned in the error
            message s *)
       Gnat_util.abort_with_message ~internal:false
         (Format.sprintf "%s" s)
  in

  (* now we build the Whyconf.config_prover for all requested provers
   * and for the prover for counterexample generation *)
  let base_provers, base_prover_ce, base_prover_warn =
    compute_base_provers config prover_str_list in
  let env =
    Gnat_util.build_env_from_config
      ~load_plugins:(not builtin_provers_only)
      ~proof_dir:!opt_proof_dir
      config in
  let provers =
    List.map (fun x -> x.prover) base_provers in
  let prover_ce =
    Option.map (fun conf_prover -> conf_prover.prover) base_prover_ce
  in
  let prover_warn =
    Option.map (fun conf_prover -> conf_prover.prover) base_prover_warn
  in
  provers, prover_ce, prover_warn, config, env

let benchmark_export_provers =
  match !opt_benchmark_export with
  | Some names ->
      if not (!opt_debug_save_vcs || !opt_debug) then
        Gnat_util.abort_with_message ~internal:true
          "--benchmark-export requires --debug-save-vcs";
      let names = String.split_on_char ',' names in
      if List.exists (fun name -> name = "") names ||
         List.length (List.sort_uniq String.compare names) <> List.length names
      then Gnat_util.abort_with_message ~internal:true
          "--benchmark-export requires distinct, nonempty prover names";
      List.map (fun name ->
        (filter_one_prover config (mk_filter_prover name)).prover)
        names
  | None -> []

(* function to build manual elements *)
(* pass proof dir and prover as args *)

let list_and_filter dir =
  try
    Array.fold_left (fun l f ->
                     if not (Sys.is_directory (Filename.concat dir f)) then
                       f :: l
                     else l) [] (Sys.readdir dir)
  with
  | Sys_error _ -> []

let join separator = function
  | [] -> ""
  | [str] -> str
  | str::strs ->
    let buf = Buffer.create 0 in
    Buffer.add_string buf str;
    List.iter (function
        | "" -> ()
        | s ->
          Buffer.add_string buf separator;
          Buffer.add_string buf s)
      strs;
    Buffer.contents buf

let build_shared proof_dir (prover: prover) =
  let prover_name = prover.prover_name in
  let shared_dir = Filename.concat proof_dir prover_name in
  let vc_files = list_and_filter shared_dir in
  let (unused, child_out) = Unix.pipe () in
  (* No better idea to get rid of child output,
     and I certainly don't want to parse it
   *)
  let user_dir = "user" in
  let prover_dir = Filename.concat user_dir prover_name in
  let update filenames =
    List.fold_left
      (fun need_update e ->
       let odir_file = Filename.concat prover_dir e in
       if not (Sys.file_exists odir_file) then
         (
           let orig_file = Filename.concat shared_dir e in
           Unix.link orig_file odir_file;
           true
         )
       else
         need_update
      ) false filenames
  in

  let exec_cmd cmd =
    let hackish_filename =
      List.fold_left (fun s fn -> s ^ fn)
                     (List.hd vc_files) (List.tl vc_files) in
    let config = get_main config in
    let limit = { Call_provers.limit_time = timelimit config;
                  limit_mem = memlimit config;
                  limit_steps = 0
                } in
    let cmd, _, _ =
      Call_provers.actualcommand
        ~cleanup:false
        ~inplace:false
        ~config
        cmd limit hackish_filename in
    Sys.command (join " " cmd)
  in

  let check_success res msg =
    if res <> 0 then Gnat_util.abort_with_message ~internal:true msg
  in

  if vc_files <> [] then
  (
    if not (Sys.file_exists user_dir) then
      Unix.mkdir user_dir 0o755;
    if not (Sys.file_exists prover_dir) then
      Unix.mkdir prover_dir 0o755;
    let file_update = update vc_files in
    let old_dir = Sys.getcwd () in
    Sys.chdir prover_dir;
    let config_prover = get_prover_config config prover in
    let configure_build = config_prover.configure_build in
    if file_update && configure_build <> "" then
      check_success (exec_cmd configure_build)
        "Problem during build configuration for prover shared files";
    List.iter (fun cmd ->
               if cmd <> "" then
                 check_success (exec_cmd cmd)
                               "Problem during build of prover shared files")
              config_prover.build_commands;
    Sys.chdir old_dir;
    Unix.close unused;
    Unix.close child_out
  )

let () =
  (* check whether we are in prepare_shared mode, if so, do just that *)
  match !opt_prepare_shared, !opt_proof_dir with
  | (true, Some pdir) ->
    List.iter (fun prover ->
      build_shared pdir prover) provers;

    let () = match prover_ce with
    | Some prover_ce ->
      build_shared pdir prover_ce;
    | None -> () in

    exit 0
  | _ -> ()

let counterexamples = !opt_ce_mode

let giant_step_rac = !opt_giant_step_rac

let rac_timelimit = !opt_rac_timelimit

let rac_prover = !opt_rac_prover

let manual_prover =
  (* sanity check - we don't allow combining
     manual with other provers. Or said otherwise, if there is more than one
     prover, they must all be automatic. *)
  match provers with
  | [] -> None
  | [x] when
      let config_prover = get_prover_config config x in
      config_prover.interactive ->
        Some x
  | _ :: _ :: _ when
     List.exists (fun p ->
       let config_prover = get_prover_config config p in
       config_prover.interactive) provers
     && not !opt_replay
     ->
       Gnat_util.abort_with_message ~internal:false
        "manual provers cannot be combined with other provers"
  | _ ->
      None

let filename =
   let is_not_why_loc s =
      not (Filename.check_suffix s "why" ||
           Filename.check_suffix s "mlw" ||
           Filename.check_suffix s "gnat-json") in
   match !opt_filename with
   | None -> Gnat_util.abort_with_message ~internal:true "No file given."
   | Some s ->
         if is_not_why_loc s then
            Gnat_util.abort_with_message ~internal:true
              (Printf.sprintf "Not a Why input file: %s." s);
         s

(* freeze values *)

let limit_time ~prover ~warning =
  if warning then
    float (!opt_warn_timeout)
  else match prover_ce, !opt_timeout with
  | Some p, _ when prover = p.prover_name &&
                   !opt_ce_timeout <> None ->
      float (Option.get !opt_ce_timeout)
  | _, None -> Call_provers.empty_limits.Call_provers.limit_time
  | _, Some x -> float (x)

type steps_convert = { add : int; mult : int }

module Steps_conversion : sig

  val convert : prover : string -> int -> int
  val back_convert : prover : string -> int -> int

end = struct

  let convert_data =
    ["cvc5",    { add = 15000;  mult = 35  };
     "cvc5_ce", { add = 15000;  mult = 35  };
     "z3",      { add = 450000; mult = 800 };
     "z3_ce",   { add = 450000; mult = 800 };
     "altergo", { add = 0;      mult = 1   };
     "colibri", { add = 2000;   mult = 1   };
    ]

  let starts_with a b =
    if String.length a > String.length b then false
    else
      a = String.sub (String.lowercase_ascii b) 0 (String.length a)

  let num_convert conv c =
    conv.add + conv.mult * c

  let num_back_convert conv c =
  (* we are adding 1 to the count because the division will round downwards,
     but we want to have the property that checks are proved with the
     reported steps *)
    (max 0 (c - conv.add)) / conv.mult + 1

  let find_convert prover =
    let rec aux l =
      match l with
      | [] -> (* Default *)
         { add = 0 ; mult = 1 }
      | (name, conv) :: rest ->
          if starts_with name prover then conv
          else aux rest
    in
    aux convert_data

  let convert ~prover c =
    num_convert (find_convert prover) c

  let back_convert ~prover c =
    num_back_convert (find_convert prover) c

end


let steps ~config_prover =
  if config_prover.command_steps = None then
    Call_provers.empty_limits.Call_provers.limit_steps
  else
    let prover = config_prover.prover.prover_name in
    let raw_steps =
      match prover_ce with
      | Some p when prover = p.prover_name -> !opt_ce_steps
      | _ -> !opt_steps
    in
    match manual_prover, raw_steps with
    | Some _, _ | _, None -> Call_provers.empty_limits.Call_provers.limit_steps
    | _, Some c -> Steps_conversion.convert ~prover c

let limit_mem () =
  match manual_prover, !opt_memlimit with
  | Some _, _ | _, None -> Call_provers.empty_limits.Call_provers.limit_mem
  | _, Some m -> m

let back_convert_steps = Steps_conversion.back_convert

let limit ~prover ~warning =
  let config_prover = get_prover_config config prover in
  let prover_name = prover.prover_name in
  { Call_provers.limit_mem = limit_mem ();
    Call_provers.limit_time = limit_time ~prover:prover_name ~warning;
    limit_steps = steps ~config_prover}

let proof_mode = !opt_proof_mode
let lazy_ = !opt_lazy
let debug = !opt_debug
let debug_save_vcs = !opt_debug_save_vcs
let debug_prover_errors = !opt_debug_prover_errors

let debug_keep_vcs = Debug.register_info_flag "keep_vcs" ~desc:"Keep@ intermediate@ prover@ files."

let _ =
  (* In normal mode, VCs are printed without indentation (and discarded
     afterwards). In debug mode, we keep the VCs and the indentation. *)
  if debug_save_vcs || debug then
    Debug.set_flag debug_keep_vcs
  else
    Debug.set_flag Driver.debug_no_indent_prover_files

let force = !opt_force
let limit_line = !opt_limit_line
let limit_region = !opt_limit_region

let parallel = !opt_parallel

let stagger_ms = !opt_stagger_ms

let stagger_window = !opt_stagger_window

let unit_name =
  let suffix = ".mlw" in
  if Strings.has_suffix filename ~suffix then
    String.sub filename 0 (String.length filename - String.length suffix)
  else Filename.chop_extension filename

let socket_name = !opt_socket_name

let stand_alone = !opt_standalone

let proof_dir = !opt_proof_dir

(* when not doing proof, stop after typing to avoid cost of the WP *)
let () =
  if proof_mode = No_WP then Debug.set_flag Typing.debug_type_only;
(*  Debug.set_flag (Debug.lookup_flag "fast_wp");*)
  let curdir = Sys.getcwd () in
  Unix.putenv "TEMP" curdir;
  Unix.putenv "TEMPDIR" curdir

let is_selected_prover p =
  try
    Some (List.find (fun g ->
      g = p) provers)
  with Not_found -> None

let is_ce_prover s p =
  counterexamples &&
  match prover_ce with
  | None -> false
  | Some cep ->
      let prover = (Session_itp.get_proof_attempt_node s p).Session_itp.prover in
      cep = prover

let replay = !opt_replay

(* TODO get_project_dir is the one from Session. We should be able to not use it *)
let db_filename = "why3session.xml"

let get_project_dir fname =
  if not (Sys.file_exists fname) then raise Not_found;
  let d =
    if Sys.is_directory fname then fname
    else if Filename.basename fname = db_filename then begin
      Filename.dirname fname
    end
    else
      begin
        try Filename.chop_extension fname
        with Invalid_argument _ -> fname^".w3s"
      end
  in
  d

let session_dir =
  let project_dir =
    try get_project_dir filename
    with Not_found ->
    Gnat_util.abort_with_message ~internal:true
      (Pp.sprintf "could not compute session file for %s" filename)
  in
  match proof_dir with
  | None -> project_dir
  | Some dir_name ->
     Filename.concat (Filename.concat dir_name "sessions")
                     (Filename.basename project_dir)

let session_file = Filename.concat session_dir db_filename

let logging = !opt_logging
let entity =
  match !opt_entity with
  | None ->
    Gnat_util.abort_with_message ~internal:true
       "option --entity was not given"
  | Some x -> x

let limit_lines =
  let init =
    match limit_line with
    | None -> []
    | Some x -> [x]
  in
  if !opt_limit_lines = "" then init
  else if not (Sys.file_exists !opt_limit_lines) then
    let msg = "file provided to --limit-lines not found: " ^ !opt_limit_lines in
    Gnat_util.abort_with_message ~internal:true msg
  else
    let cin = open_in !opt_limit_lines in
    let rec read_line acc =
      try read_line (Gnat_expl.parse_line_spec (String.trim (input_line cin)) :: acc)
      with End_of_file -> acc
    in
    List.rev (read_line init)

let cache_parameters () =
  let open Json_base in
  let option f = function None -> Null | Some x -> f x in
  let location loc =
    List (List.map (fun loc ->
      let file, line, col = Gnat_loc.explode loc in
      Record ["file", String file; "line", Int line; "column", Int col]) loc)
  in
  let line = function
    | Gnat_expl.Limit_Line loc -> Record ["line", location loc]
    | Gnat_expl.Limit_Check check -> Record [
        "check", String (Gnat_expl.check_kind_to_ada check.Gnat_expl.check_kind);
        "location", location check.Gnat_expl.sloc
      ]
  in
  let region region =
    let context, file, first, last = Gnat_loc.explode_region region in
    Record ["context", location context; "file", String file;
            "first_line", Int first; "last_line", Int last]
  in
  let limits limits = Record [
    "time", StandardFloat limits.Call_provers.limit_time;
    "memory", Int limits.Call_provers.limit_mem;
    "steps", Int limits.Call_provers.limit_steps
  ] in
  let prover p = Record [
    "name", String p.prover_name;
    "alternative", String p.prover_altern
  ] in
  let attempt ~warning p = Record [
    "prover", prover p;
    "limits", limits (limit ~prover:p ~warning)
  ] in
  let rac =
    if not giant_step_rac then Null
    else
      let rac_limits = match prover_ce with
        | None -> Call_provers.empty_limits
        | Some p -> limit ~prover:p ~warning:false
      in
      let rac_limits = match rac_timelimit with
        | None -> rac_limits
        | Some time -> { rac_limits with Call_provers.limit_time = float time }
      in
      Record [
        "prover", option (fun name ->
          prover (filter_one_prover config (mk_filter_prover name)).prover) rac_prover;
        "limits", limits rac_limits
      ]
  in
  let flags = Debug.list_flags () |> List.filter_map (fun (name, flag, _, _) ->
    if Debug.test_flag flag then Some name else None) |> List.sort String.compare in
  (* Keep this explicit schema in sync with result-affecting configuration.
     Resource contents are hashed separately; input/resource paths, server
     plumbing, parallelism, and the spelling or order of options are not proof
     inputs. Source filenames in proof restrictions remain significant.
     Prover order is significant for default warning prover. *)
  let parameters = Record [
    "entity", Int entity;
    "proof_mode", String (match proof_mode with
      | Progressive -> "progressive" | No_WP -> "no_wp" | All_Split -> "all_split"
      | Per_Path -> "per_path" | Per_Check -> "per_check");
    "lazy", Bool lazy_;
    "force", Bool force;
    "replay", Bool replay;
    "provers", List (List.map (attempt ~warning:false) provers);
    "counterexamples", Bool counterexamples;
    "counterexample_prover", option (attempt ~warning:false) prover_ce;
    "warning_prover", option (attempt ~warning:true) prover_warn;
    "giant_step_rac", Bool giant_step_rac;
    "rac", rac;
    "limit_lines", List (List.sort_uniq Stdlib.compare (List.map line limit_lines));
    "limit_region", option region limit_region;
    "debug", Bool debug;
    "debug_save_vcs", Bool debug_save_vcs;
    "debug_prover_errors", Bool debug_prover_errors;
    "debug_flags", List (List.map (fun name -> String name) flags);
    "logging", Bool logging;
    "stagger_ms", Int stagger_ms;
    "stagger_window", option (fun n -> Int n) stagger_window
  ] in
  Format.asprintf "%a" print_json_single_line parameters
