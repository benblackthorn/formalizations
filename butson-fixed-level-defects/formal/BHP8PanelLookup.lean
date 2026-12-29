module

public import BHP8OcticGrid

public section

namespace Butson.EightMoment.Exact.Packet

/-- Read a six-entry list at its zero-based coordinate. -/
@[expose] def sixWay {α : Type} (a b c d e f : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- Read a table of six rows of length six at the indicated seed cell. -/
@[expose] def square {α : Type} (a b c d e f : Fin 6 → α) (i : Site) : α :=
  sixWay a b c d e f i.1 i.2

end Butson.EightMoment.Exact.Packet
