(** Whole-run cache for GNATWhy3 reports. A hit lets the caller reuse the
    report from a previous invocation and skip VC generation and proving.
    The cache stores serialized reports as opaque bytes. The caller handles
    report output and cache attribution. *)

type t
(** The selected cache backend and the key for one invocation. *)

val create : Gnat_cache_client.t -> t option
(** [create client] computes a key from the effective proof settings, input
    contents, and tracked dependencies, including [why3session.xml] when
    the run can reuse a saved session. Call it before proving can update
    that file. Returns [None] when an interactive prover is selected or
    the key cannot be computed. *)

val get : warn:(string -> unit) -> t -> (string * string) option
(** [get ~warn cache] returns [Some (source, report)] on a hit. The source
    is ["file"] or ["memcached"]. Missing or unreadable entries and entries
    whose checksum does not match the key and report bytes return [None].
    Call [warn] when the configured Memcached host cannot be resolved. *)

val set : t -> string -> unit
(** [set cache report] stores the completed report under the same key
    used for lookup. Storage is best effort. *)
