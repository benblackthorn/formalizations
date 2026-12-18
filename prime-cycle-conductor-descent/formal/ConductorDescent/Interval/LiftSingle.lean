module

public import ConductorDescent.Interval.LiftRules

/-!
# Single letters and empty spots

A singleton is at the high time given by its first
moment. It contributes the square of that same digit
to the second moment.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset

/-- A refinement of the low table to nine times. -/
structure Split (n : Spot → ℕ) where
  /-- Correction digit attached to the chosen coordinates. -/
  carry : F
  /-- Population at each possible high digit of a spot. -/
  cells : Spot → F → ℕ
  low : ∀ s, (∑ u, cells s u) = n s
  size : ∀ b x u, (∑ p, ∑ c, cells ⟨b,x,p,c⟩ u) = 3

variable {n : Spot → ℕ} (a : Split n)

/-- The variables obtained from a refinement. -/
@[expose]
def Split.vars : Key → F
  | none => a.carry
  | some (sq,s) => moment sq (a.cells s)

private theorem singleton {f : F → ℕ} (h : (∑ u, f u) = 1) :
    f (moment false f) = 1 ∧ moment true f = (moment false f)^2 := by
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero (h ▸ (by decide : (1 : ℕ) ≠ 0) :
    (∑ u, f u) ≠ 0)
  have e := add_sum_erase univ f (mem_univ u)
  have one : f u = 1 := by omega
  have rest : (∑ v ∈ univ.erase u, f v) = 0 := by omega
  have eq (sq : Bool) : moment sq f = weight sq u := by
    rw [moment,Fintype.sum_eq_single u,one,Nat.cast_one,one_mul]
    intro v ne
    rw [sum_eq_zero_iff.mp rest v (mem_erase.mpr ⟨ne,mem_univ _⟩),Nat.cast_zero,zero_mul]
  rw [eq,eq]
  exact ⟨one,rfl⟩

private theorem empty (sq : Bool) (s : Spot) (h : n s = 0) : moment sq (a.cells s) = 0 := by
  have z (u : F) := sum_eq_zero_iff.mp ((a.low s).trans h) u (mem_univ _)
  simp [moment,z]

theorem Split.first (s : Spot) : X n a.vars s = moment false (a.cells s) := by
  by_cases h : n s = 0
  · simp [X,restrict,active,h,empty a false s h]
  simp [X,restrict,active,Split.vars,Nat.pos_of_ne_zero h]

theorem Split.second (s : Spot) : Y n a.vars s = moment true (a.cells s) := by
  by_cases h : n s = 0
  · simp [Y,restrict,active,h,empty a true s h]
  by_cases e : n s = 1
  · rw [Y,ite_eq_left e,a.first]
    exact (singleton ((a.low s).trans e)).2.symm
  simp [Y,restrict,active,e,Split.vars,show 1 < n s by omega]

theorem Split.hit {s : Spot} (h : n s = 1) : a.cells s (X n a.vars s) = 1 := by
  rw [a.first]
  exact (singleton ((a.low s).trans h)).1

end ConductorDescent.Interval.Lift
