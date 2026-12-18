module

public import ConductorDescent.Interval.LiftLags

/-!
# Four singleton spots in one low fibre

Both remaining tables have a single letter at each of
the four indicated spots. Equal first moments put all
four at the same high time, where only three fit.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset

/-- Four letters in the first row at low time one. -/
@[expose]
def mark (p : Bool) (c : Fin 7) : Spot := ⟨false,1,p,c⟩

/-- The conditions on the low table used for the capacity contradiction. -/
@[expose]
def Singles (n : Spot → ℕ) : Prop :=
  n (mark false 2) = 1 ∧ n (mark false 3) = 1 ∧
  n (mark false 5) = 1 ∧ n (mark true 1) = 1

/-- The three equalities needed from the moment equations. -/
@[expose]
def Blocked (n : Spot → ℕ) : Prop :=
  ∀ v, Valid n v →
    X n v (mark false 2) = X n v (mark false 3) ∧
    X n v (mark false 2) = X n v (mark false 5) ∧
    X n v (mark false 2) = X n v (mark true 1)

theorem singles {t : Prism.Table} (h : t = Prism.left ∨ t = Prism.right) :
    Singles (count t) := by
  rcases h with rfl | rfl <;> unfold Singles <;> decide +kernel

private theorem capacity (f : Bool → Fin 7 → ℕ) (size : (∑ p, ∑ c, f p c) = 3)
    (a : f false 2 = 1) (b : f false 3 = 1) (c : f false 5 = 1) (d : f true 1 = 1) :
    False := by
  simp only [Fintype.sum_bool,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at size
  change f true 0 + (f true 1 + (f true 2 + (f true 3 + (f true 4 + (f true 5 + f true 6))))) +
    (f false 0 + (f false 1 + (f false 2 + (f false 3 + (f false 4 +
      (f false 5 + f false 6)))))) = 3 at size
  omega

theorem Blocked.impossible {n : Spot → ℕ} (h : Blocked n) (s : Singles n)
    (a : Split n) (valid : Valid n a.vars) : False := by
  obtain ⟨ab,ac,ad⟩ := h a.vars valid
  obtain ⟨i,j,k,l⟩ := s
  let u := X n a.vars (mark false 2)
  refine capacity (fun p c => a.cells (mark p c) u) (a.size false 1 u)
    (a.hit i) ?_ ?_ ?_ <;> unfold u
  · rw [ab]; exact a.hit j
  · rw [ac]; exact a.hit k
  rw [ad]; exact a.hit l

end ConductorDescent.Interval.Lift
