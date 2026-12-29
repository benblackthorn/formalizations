module

public import BHT11ClockLane

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/- q may be composite. For a fixed first frequency and attained label,
   subtract a single representative of that fibre. -/
noncomputable section
namespace BHP9.Clock

open Butson.PrimeClock renaming Word → Wave
/-- Two residue words giving the row and column frequencies. -/
abbrev Pair (q r : ℕ) := Wave q r × Wave q r

variable {q r : ℕ} [NeZero q]

/-- Dot product of the frequency words modulo the clock period. -/
@[expose] def tag (x : Pair q r) : ZMod q := ∑ i, x.1 i * x.2 i

/-- Sum a residue-indexed dimension over all frequency pairs with their multiplicities. -/
@[expose] def total (r : ℕ) (D : ZMod q → ℕ) : ℕ :=
  ∑ x : Pair q r, D (tag x)

/-- One representative of a prescribed dot-product fibre, with zero for an empty fibre. -/
private def base (a : Wave q r) (t : ZMod q) : Wave q r := by
  classical
  exact if h : ∃ b : Wave q r, tag (a,b) = t then Classical.choose h else 0

private theorem base_spec (a b : Wave q r) : tag (a,base a (tag (a,b))) = tag (a,b) := by
  classical
  have h : ∃ c : Wave q r, tag (a,c) = tag (a,b) := ⟨b,rfl⟩
  unfold base
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Translate a frequency pair by the chosen representative while retaining the fibre label. -/
private def slide (q r : ℕ) [NeZero q] : Pair q r × ZMod q ≃ Pair q r × ZMod q where
  toFun x := ((x.1.1, x.1.2 - base x.1.1 x.2), x.2)
  invFun y := ((y.1.1, y.1.2 + base y.1.1 y.2), y.2)
  left_inv x := by
    rcases x with ⟨⟨a,b⟩,t⟩
    simp only [sub_add_cancel]
  right_inv y := by
    rcases y with ⟨⟨a,b⟩,t⟩
    simp only [add_sub_cancel_right]

private theorem marked (x : Pair q r) : tag (slide q r (x,tag x)).1 = 0 := by
  rcases x with ⟨a,b⟩
  change (∑ i, a i * (b i - base a (tag (a,b)) i)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  change tag (a,b) - tag (a,base a (tag (a,b))) = 0
  rw [base_spec, sub_self]

theorem size (q r : ℕ) [NeZero q] : Fintype.card (Pair q r) = (q^r)^2 := by
  unfold Pair Wave
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_two]

theorem neutral (r : ℕ) (D : ZMod q → ℕ) : (q^r)^2 * D 0 ≤ q * total r D := by
  let f (x : Pair q r × ZMod q) := D (tag x.1)
  calc
    _ = ∑ _ : Pair q r, D 0 := by
      simp only [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ x : Pair q r, ∑ t : ZMod q, f (slide q r (x,t)) := by
      refine Finset.sum_le_sum ?_
      intro x _
      have h := Finset.single_le_sum (f := fun t => f (slide q r (x,t)))
        (fun t _ => Nat.zero_le _) (Finset.mem_univ (tag x))
      dsimp only [f] at h
      rw [marked] at h
      exact h
    _ = ∑ x : Pair q r × ZMod q, f (slide q r x) :=
      (Fintype.sum_prod_type (fun x : Pair q r × ZMod q => f (slide q r x))).symm
    _ = ∑ x : Pair q r × ZMod q, f x := Equiv.sum_comp (slide q r) f
    _ = q * total r D := by
      rw [Fintype.sum_prod_type f]
      change (∑ x : Pair q r, ∑ _ : ZMod q, D (tag x)) = q * total r D
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        Nat.cast_id, ← Finset.mul_sum, total]

end BHP9.Clock
end
