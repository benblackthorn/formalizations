module

public import BHInversionBorderStatement
public import Mathlib.Algebra.Field.ZMod

public section

noncomputable section

namespace BHInversionBorder

variable {p : ℕ} [Fact p.Prime]

theorem generator (p : ℕ) [Fact p.Prime] : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, h⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers h, Nat.card_eq_fintype_card, Fintype.card_units,
    ZMod.card]

variable [NeZero (p - 1)] {g : (ZMod p)ˣ}

/-- Nonzero field labels arranged in the cyclic order of the word. -/
@[expose] def powers (h : orderOf g = p - 1) : Cycle p ≃ (ZMod p)ˣ := by
  let f (j : Cycle p) := g ^ j.val
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro i j e
    apply ZMod.val_injective
    have same := (pow_eq_pow_iff_modEq (x := g) (n := i.val) (m := j.val)).mp e
    rw [h, Nat.ModEq, Nat.mod_eq_of_lt i.val_lt, Nat.mod_eq_of_lt j.val_lt] at same
    exact same
  · rw [Fintype.card_units, ZMod.card, ZMod.card]

theorem powers_val (h : orderOf g = p - 1) (j : Cycle p) :
    (powers h j : ZMod p) = label g j := rfl

omit [NeZero (p - 1)] in
theorem label_zero (g : (ZMod p)ˣ) : label g 0 = 1 := by
  simp [label]

theorem label_ne_one (h : orderOf g = p - 1) {s : Cycle p} (hs : s ≠ 0) :
    label g s ≠ 1 := by
  intro e
  apply hs
  apply (powers h).injective
  apply Units.val_injective
  rw [powers_val, powers_val, label_zero, e]

theorem label_add (h : orderOf g = p - 1) (i j : Cycle p) :
    label g (i + j) = label g i * label g j := by
  rw [label, label, label, ← Units.val_mul, ← pow_add, ZMod.val_add]
  apply congrArg Units.val
  exact pow_eq_pow_of_modEq (by simp [Nat.ModEq]) (h ▸ pow_orderOf_eq_one g)

theorem label_neg (h : orderOf g = p - 1) (i : Cycle p) :
    label g (-i) = (label g i)⁻¹ := by
  have mul := label_add h (-i) i
  rw [neg_add_cancel, label_zero] at mul
  exact eq_inv_of_mul_eq_one_left mul.symm

end BHInversionBorder
end
