(* File and memcached backends shared by GNATWhy3 caches. *)

type t

exception Invalid_spec of string

val create : string -> t
(** Parse and validate a file:<directory> or hostname:port specification.
    Does not connect to a memcached server. *)

val source : t -> string
(** Either "file" or "memcached". *)

val get : warn:(string -> unit) -> t -> string -> string option
(** Missing, unreadable, oversized, or truncated entries are cache misses.
    Call [warn] when the configured Memcached host cannot be resolved.
    Runtime cache failures never prevent proof execution. *)

val set : t -> string -> string -> unit
(** Best-effort insertion. File entries are installed atomically. *)
