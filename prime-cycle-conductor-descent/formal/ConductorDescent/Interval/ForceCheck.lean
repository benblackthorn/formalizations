module

public import ConductorDescent.Interval.ForceSeparate
public import ConductorDescent.Interval.ThirdTables

/-!
# Five tests on the quotient profiles

The first test bounds a subtotal from below. The remaining
tests bound weighted sums from above.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

/-- Five separating forms indexed by the direction of the strict inequality. -/
@[expose]
def forms : List (Bool × (Fin 7 → ℕ)) :=
  [(false, ![0,0,1,1,1,1,0]), (true, ![0,1,2,0,1,2,2]), (true, ![0,2,2,1,0,2,1]),
    (true, ![0,1,2,0,1,1,2]), (true, ![0,2,1,1,0,2,1])]

/-- At least one test is violated by a given pair of profiles. -/
@[expose]
def rejects (p : Shape) (z : Row × Row) : Bool :=
  forms.any fun r => separated p z.1 z.2 r.1 r.2

theorem reject {G : Type u} [Group G] [Fintype G] {p : Shape}
    (n : Fintype.card G = 27) (v : Valid p.1) (w : Valid p.2)
    (empty : (pool p).all (rejects p) = true) : ¬ Occurs G p := by
  rintro ⟨a,b,ε,h⟩
  obtain ⟨π,onto⟩ := Nine.third n
  obtain ⟨c,d,u,l,r⟩ := h.rebased onto
  have mem := pool_read (u.diagram n onto) v w l r
  obtain ⟨f,_,bad⟩ := List.any_eq_true.mp (List.all_eq_true.mp empty _ mem)
  exact consistent u n onto v w bad

end ConductorDescent.Interval.Force
