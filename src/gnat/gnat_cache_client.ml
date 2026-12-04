(* Native counterparts of the Ada Filecache_Client and Memcache_Client.
   Keep the transport independent of proof inputs and report serialization. *)

type t = File of string | Memcached of string * int

exception Invalid_spec of string
exception Protocol_error
exception Unknown_host of string

let create spec =
  let invalid s = raise (Invalid_spec s) in
  let colon =
    match String.index_opt spec ':' with
    | Some i -> i
    | None -> invalid "the expected format of option --memcached-server is hostname:portnumber, but no colon was found"
  in
  let first = String.sub spec 0 colon in
  let rest = String.sub spec (colon + 1) (String.length spec - colon - 1) in
  if first = "" then invalid "cache specification has an empty cache kind/hostname";
  if rest = "" then invalid "cache specification has an empty port or directory";
  if first = "file" then begin
    if not (Sys.file_exists rest && Sys.is_directory rest) then
      invalid ("file caching: expected an existing directory: " ^ rest);
    File rest
  end else begin
    let port =
      try int_of_string rest with Failure _ -> 0
    in
    if port < 1 || port > 65535 then
      invalid "port value should be an integer between 1 and 65535";
    Memcached (first, port)
  end

let source = function File _ -> "file" | Memcached _ -> "memcached"

(* Bound allocation even for corrupt entries or malformed server replies. *)
let max_value_length = 64 * 1024 * 1024
let timeout = 2.0

let protect f finally =
  match f () with
  | result -> finally (); result
  | exception e -> finally (); raise e

let read_file file =
  let ic = open_in_bin file in
  protect (fun () ->
    let n = in_channel_length ic in
    if n > max_value_length then raise Protocol_error;
    really_input_string ic n)
    (fun () -> close_in_noerr ic)

let with_socket host port f =
  let addresses = Unix.getaddrinfo host (string_of_int port)
    [Unix.AI_SOCKTYPE Unix.SOCK_STREAM] in
  if addresses = [] then raise (Unknown_host host);
  let rec connect = function
    | [] -> raise Protocol_error
    | address :: rest ->
        let fd = Unix.socket address.Unix.ai_family Unix.SOCK_STREAM 0 in
        Unix.set_close_on_exec fd;
        try
          Unix.set_nonblock fd;
          (try Unix.connect fd address.Unix.ai_addr with
           | Unix.Unix_error ((Unix.EINPROGRESS | Unix.EWOULDBLOCK), _, _) ->
               let _, writable, _ = Unix.select [] [fd] [] timeout in
               if writable = [] then raise Protocol_error;
               match Unix.getsockopt_error fd with
               | None -> ()
               | Some e -> raise (Unix.Unix_error (e, "connect", host)));
          Unix.clear_nonblock fd;
          Unix.setsockopt_float fd Unix.SO_RCVTIMEO timeout;
          Unix.setsockopt_float fd Unix.SO_SNDTIMEO timeout;
          fd
        with Unix.Unix_error _ | Protocol_error ->
          Unix.close fd;
          connect rest
  in
  let fd = connect addresses in
  protect (fun () -> f fd) (fun () -> Unix.close fd)

let send fd s =
  let rec loop offset =
    if offset < String.length s then begin
      let n = Unix.write_substring fd s offset (String.length s - offset) in
      if n = 0 then raise Protocol_error;
      loop (offset + n)
    end
  in
  (* A server closing mid-write must yield EPIPE, not kill GNATWhy3. Restore
     the caller's signal disposition after this synchronous cache operation. *)
  let previous =
    try Some (Sys.signal Sys.sigpipe Sys.Signal_ignore)
    with Invalid_argument _ -> None
  in
  protect (fun () -> loop 0) (fun () ->
    Option.iter (fun handler -> Sys.set_signal Sys.sigpipe handler) previous)

(* Use buffered input for replies, but frame values using their byte count,
   not an END marker that could also occur inside the value. *)
let with_input fd f =
  let input_fd = Unix.dup fd in
  Unix.set_close_on_exec input_fd;
  let ic = Unix.in_channel_of_descr input_fd in
  protect (fun () -> f ic) (fun () -> close_in_noerr ic)

let read_line ic =
  let b = Buffer.create 80 in
  let rec loop () =
    let c = input_char ic in
    if c = '\r' then begin
      if input_char ic <> '\n' then raise Protocol_error;
      Buffer.contents b
    end else begin
      if c = '\n' || Buffer.length b >= 4096 then raise Protocol_error;
      Buffer.add_char b c;
      loop ()
    end
  in
  loop ()

let memcached_get host port key =
  with_socket host port (fun fd ->
    send fd ("get " ^ key ^ "\r\n");
    with_input fd (fun ic ->
      match String.split_on_char ' ' (read_line ic) with
      | ["END"] -> None
      | ["VALUE"; reply_key; _flags; length] when reply_key = key ->
          let length =
            try int_of_string length with Failure _ -> raise Protocol_error
          in
          if length < 0 || length > max_value_length then raise Protocol_error;
          let value = really_input_string ic length in
          if really_input_string ic 2 <> "\r\n" || read_line ic <> "END" then
            raise Protocol_error;
          Some value
      | _ -> raise Protocol_error))

let memcached_set host port key value =
  with_socket host port (fun fd ->
    send fd (Printf.sprintf "set %s 0 0 %d\r\n" key (String.length value));
    send fd value;
    send fd "\r\n";
    with_input fd (fun ic ->
      if read_line ic <> "STORED" then raise Protocol_error))

let file_set dir key value =
  let name, oc = Filename.open_temp_file ~temp_dir:dir
    ~mode:[Open_binary] ".gnatwhy3-cache-" ".tmp" in
  protect (fun () ->
    output_string oc value;
    close_out oc;
    Unix.rename name (Filename.concat dir key))
    (fun () ->
      close_out_noerr oc;
      try Sys.remove name with Sys_error _ -> ())

let is_cache_error = function
  | Sys_error _ | Unix.Unix_error _ | Sys_blocked_io
  | End_of_file | Not_found | Protocol_error | Unknown_host _ -> true
  | _ -> false

let get ~warn cache key =
  try
    match cache with
    | File dir -> Some (read_file (Filename.concat dir key))
    | Memcached (host, port) -> memcached_get host port key
  with
  | Unknown_host host ->
      warn (Printf.sprintf "warning: cannot resolve Memcached host %S" host);
      None
  | e when is_cache_error e -> None

let set cache key value =
  if String.length value <= max_value_length then
    try
      match cache with
      | File dir -> file_set dir key value
      | Memcached (host, port) -> memcached_set host port key value
    with e when is_cache_error e -> ()
