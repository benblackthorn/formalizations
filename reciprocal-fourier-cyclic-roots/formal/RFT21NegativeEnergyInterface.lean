module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

public section

/- A strict energy descent on integer exponents. No order chosen
   on the labels; the missing level is chosen before any transfer. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Exponents
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommMonoid R]

/-- Monomial in the labelled elements with the given exponent vector. -/
@[expose] def letters (f : ι → R) (a : ι → ℕ) : R := ∏ i, f i ^ a i

/-- Sum of squares of the exponents. -/
@[expose] def potential (a : ι → ℕ) : ℕ := ∑ i, (a i)^2

/-- Increase one exponent by one. -/
@[expose] def raiseAt (a : ι → ℕ) (i j : ι) : ℕ := if j=i then a j+1 else a j

/-- Decrease one exponent by one, stopping at zero. -/
@[expose] def lowerAt (a : ι → ℕ) (i j : ι) : ℕ := if j=i then a j-1 else a j

omit [Fintype ι] in
theorem restore (a : ι → ℕ) (i : ι) (hi : 0 < a i) :
    raiseAt (lowerAt a i) i = a := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [raiseAt, lowerAt]
    exact Nat.sub_add_cancel hi
  · simp only [raiseAt,lowerAt,ite_eq_right h]

theorem letters_raise (f : ι → R) (a : ι → ℕ) (i : ι) :
    letters f (raiseAt a i) = letters f a * f i := by
  have away : (∏ j ∈ Finset.univ.erase i, f j ^ raiseAt a i j) =
      ∏ j ∈ Finset.univ.erase i, f j ^ a j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [raiseAt,ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [letters,letters,← Finset.mul_prod_erase Finset.univ
    (fun j => f j ^ raiseAt a i j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => f j ^ a j) (Finset.mem_univ i),away]
  rw [raiseAt,ite_eq_left rfl,pow_succ,mul_right_comm]

theorem letters_lower (f : ι → R) (a : ι → ℕ) (i : ι) (hi : 0 < a i) :
    letters f a = letters f (lowerAt a i) * f i := by
  rw [← letters_raise,restore a i hi]

theorem potential_raise (a : ι → ℕ) (i : ι) :
    potential (raiseAt a i) = potential a + 2*a i + 1 := by
  have away : (∑ j ∈ Finset.univ.erase i, (raiseAt a i j)^2) =
      ∑ j ∈ Finset.univ.erase i, (a j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [raiseAt,ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [potential,potential,← Finset.add_sum_erase Finset.univ
    (fun j => (raiseAt a i j)^2) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (a j)^2) (Finset.mem_univ i),away]
  rw [raiseAt,ite_eq_left rfl]
  ring

theorem potential_lower (a : ι → ℕ) (i : ι) (hi : 0 < a i) :
    potential (lowerAt a i) < potential a := by
  have e := potential_raise (lowerAt a i) i
  rw [restore a i hi] at e
  rw [e]
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem potential_move (a : ι → ℕ) (i j : ι) (h : a j+1 < a i) :
    potential (raiseAt (lowerAt a i) j) < potential a := by
  have neq : j ≠ i := by
    intro eq
    subst j
    exact (not_lt_of_ge (Nat.le_succ _)) h
  have hi : 0 < a i := lt_trans (Nat.succ_pos _) h
  have gap : a j < a i - 1 := by
    have h' : a j + 1 < (a i - 1) + 1 := by
      rw [Nat.sub_add_cancel hi]
      exact h
    exact Nat.lt_of_succ_lt_succ h'
  have e := potential_raise (lowerAt a i) i
  have at_i : lowerAt a i i = a i - 1 := by simp [lowerAt]
  rw [restore a i hi,at_i] at e
  rw [potential_raise]
  have u : lowerAt a i j = a j := by simp [lowerAt,neq]
  rw [u,e]
  have twice : 2 * a j < 2 * (a i - 1) := by
    rw [two_mul,two_mul]
    exact add_lt_add gap gap
  exact Nat.succ_lt_succ (add_lt_add_of_le_of_lt le_rfl twice)

omit [DecidableEq ι] in
theorem missing_level (a : ι → ℕ) (o : ι) (ho : a o = 0) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Fintype.card ι ∧ ∀ j : ι, a j ≠ t := by
  let S := Finset.univ.image a
  let T := Finset.range (Fintype.card ι + 1)
  have small : S.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_image_le
  have miss : ∃ t ∈ T, t ∉ S := by
    by_contra h
    have sub : T ⊆ S := by
      intro t ht
      by_contra hn
      exact h ⟨t,ht,hn⟩
    have over := (Finset.card_le_card sub).trans small
    rw [show T.card = Fintype.card ι + 1 from Finset.card_range _] at over
    exact (Nat.not_succ_le_self _) over
  obtain ⟨t,ht,hs⟩ := miss
  have bound : t < Fintype.card ι + 1 := Finset.mem_range.mp ht
  have away (j : ι) : a j ≠ t := fun h => hs (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,h⟩)
  have nz : t ≠ 0 := fun h => away o (ho.trans h.symm)
  exact ⟨t,Nat.pos_of_ne_zero nz,Nat.le_of_lt_succ bound,away⟩

end Exponents
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
