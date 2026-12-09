open Base

type ('symbol, 'cmp) t
(** Persistent congruence closure over applications. Each symbol must identify a single
    operation, including any relevant sort information. Constants are applications with no
    arguments. *)

type id
type relation = Equal | Distinct | Unknown

val empty : ('symbol, 'cmp) Comparator.t -> ('symbol, 'cmp) t

val intern : ('s, 'cmp) t -> 's -> id list -> ('s, 'cmp) t * id
(** IDs belong to the version that returned them and its descendants. Sibling versions may
    allocate the same ID for different applications. *)

val lookup : ('s, 'cmp) t -> 's -> id list -> id option
(** Looks up an application modulo the current argument equivalences. *)

val equate : ('s, 'cmp) t -> id -> id -> ('s, 'cmp) t
val separate : ('s, 'cmp) t -> id -> id -> ('s, 'cmp) t
val relate : ('s, 'cmp) t -> id -> id -> relation
val has_disequality : ('s, 'cmp) t -> id -> bool
