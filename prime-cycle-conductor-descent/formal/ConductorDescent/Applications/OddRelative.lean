module

public import ConductorDescent.Applications.OddAffine
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Find

/-!
# Choosing the relative multiplier

For a fixed dilation of the first row, let the second dilation
agree with it up to sign. Choose the least positive additional
multiplier on the second mask. Reflection places it in the
lower half of the nonzero residues.
-/

public section

namespace ConductorDescent.OddCatalog

/-- A choice of the relative multiplier is feasible. -/
@[expose]
def Represents (T : Finset (ZMod 29)) (j : ℕ) (a : ZMod 29) (d : ℕ) : Prop :=
  0 < d ∧ d < 29 ∧ ∃ c e, (c = a ∨ c = -a) ∧ T = pull c e (pull d 0 (sites j))

variable {a c : ZMod 29} {j d : ℕ} {T : Finset (ZMod 29)}

theorem represents_exists (ha : a ≠ 0) (hc : c ≠ 0) {b : ZMod 29}
    (ht : T = pull c b (sites j)) : ∃ r, Represents T j a r := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hn := div_ne_zero hc ha
  refine ⟨(c / a).val, (ZMod.val_pos.mpr hn), (c / a).val_lt, a, b / (c / a),
    Or.inl rfl, ?_⟩
  rw [pull_twice, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, mul_div_cancel₀ _ hn,
    add_zero, ht]

theorem Represents.change {r : ℕ} (h : Represents T j a d) (hr : 0 < r) (hr' : r < 29)
    (he : pull d 0 (sites j) = pull r 0 (sites j) ∨
      pull d 0 (sites j) = pull (-↑r) 0 (sites j)) : Represents T j a r := by
  obtain ⟨_, _, c, e, hc, ht⟩ := h
  refine ⟨hr, hr', ?_⟩
  rcases he with h | h
  · exact ⟨c, e, hc, by rwa [h] at ht⟩
  refine ⟨-c, -e, ?_, ?_⟩
  · rcases hc with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  rw [ht, h, pull_twice, pull_twice, neg_mul, neg_mul, mul_neg, mul_neg]

theorem least_representation (h : ∃ r, Represents T j a r) :
    ∃ r, Represents T j a r ∧ r ≤ 14 ∧ ∀ t < r, ¬Represents T j a t := by
  classical
  have hx := Nat.find_spec h
  have hd := hx.2.1
  refine ⟨_, hx, ?_, fun _ hlt => Nat.find_min h hlt⟩
  by_contra! hn
  apply Nat.find_min h (show 29 - Nat.find h < Nat.find h by omega)
  refine hx.change (by omega) (by omega) (Or.inr ?_)
  rw [Nat.cast_sub hd.le, show (↑(29 : ℕ) : ZMod 29) = 0 by decide, zero_sub, neg_neg]

end ConductorDescent.OddCatalog
