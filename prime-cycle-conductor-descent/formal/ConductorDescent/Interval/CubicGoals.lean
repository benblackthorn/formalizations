module

public import ConductorDescent.Interval.CubicCertificate
public import ConductorDescent.Interval.LiftBlocked

/-!
# The three required differences

The first right-hand reduction will supply one extra
sum of three first moments. After its use, the same
three differences suffice in both tables.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

/-- Compare the first marked colour with a second singleton spot. -/
@[expose]
def difference (p : Bool) (c : Fin 7) : Form :=
  [(false,some (false,mark false 2)),(true,some (false,mark p c))]

/-- An intermediate equation, with one term at each low time. -/
@[expose]
def extra : Form :=
  [(false,some (false,⟨false,0,false,2⟩)),
   (false,some (false,⟨false,1,true,3⟩)),
   (false,some (false,⟨false,2,false,5⟩))]

theorem difference_zero {n : Spot → ℕ} {v : Key → F} {p : Bool} {c : Fin 7}
    (h : expression n v (difference p c) = 0) :
    X n v (mark false 2) = X n v (mark p c) := by
  apply sub_eq_zero.mp
  simpa [expression,difference,X,sub_eq_add_neg] using h

theorem close {n : Spot → ℕ} {p : Plan} {gs : List Form}
    (ok : p.check n gs = true) (prev : ∀ v, Valid n v → Zeros n v gs)
    {u v w : List Pack}
    (a : Check n p (difference false 3) u) (b : Check n p (difference false 5) v)
    (c : Check n p (difference true 1) w) : Blocked n := by
  intro x h
  have z := prev x h
  exact ⟨difference_zero (a.forces ok h z),difference_zero (b.forces ok h z),
    difference_zero (c.forces ok h z)⟩

theorem no_extra {n : Spot → ℕ} (v : Key → F) : Zeros n v [] :=
  fun _ h => False.elim (List.not_mem_nil h)

end ConductorDescent.Interval.Cubic
