module

public import BHSecantCountsStatement

import Mathlib.FieldTheory.Finite.Basic

/-! At zero the secant slopes are precisely the squares. At a nonzero
centre every unit is a ratio of two slopes from nonzero endpoints. -/

public section

namespace Butson.Secant

variable {p : ℕ} [Fact p.Prime]

private theorem zero_slopes :
    D (Equiv.inv (ZMod p)) 0 =
      ((powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range : Set (ZMod p)ˣ) := by
  ext d
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨Units.mk0 y⁻¹ (inv_ne_zero hy), Units.ext ?_⟩
    change ((Units.mk0 y⁻¹ (inv_ne_zero hy) : (ZMod p)ˣ) ^ 2 : (ZMod p)ˣ).val = _
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← h]
    rw [Equiv.inv_apply, inv_zero, zero_sub, zero_sub, neg_div_neg_eq,
      div_eq_mul_inv, sq]
  · rintro ⟨u, rfl⟩
    refine ⟨(u : ZMod p)⁻¹, inv_ne_zero u.ne_zero, ?_⟩
    rw [Equiv.inv_apply, inv_zero, zero_sub, zero_sub, neg_div_neg_eq,
      div_eq_mul_inv, inv_inv, powMonoidHom_apply, Units.val_pow_eq_pow_val, sq]

/-- The square subgroup has index two in the unit group of an odd prime field. -/
theorem inversion_index_zero (hp : 5 ≤ p) : m (Equiv.inv (ZMod p)) 0 = 2 := by
  let S := (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have e : ratioGroup (Equiv.inv (ZMod p)) 0 = S := by
    rw [ratioGroup, zero_slopes]
    apply le_antisymm
    · apply (Subgroup.closure_le S).mpr
      rintro _ ⟨d, hd, d', hd', rfl⟩
      exact S.div_mem hd hd'
    · intro u hu
      exact Subgroup.subset_closure ⟨u, hu, 1, S.one_mem, (div_one u).symm⟩
  have h := (Fact.out : p.Prime).even_sub_one (by omega)
  rw [m, e]
  unfold S
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units]
  exact Nat.gcd_eq_right (even_iff_two_dvd.mp h)

private theorem slope_at {c y : ZMod p} (hc : c ≠ 0) (hy : y ≠ 0) (ne : y ≠ c) :
    ∃ d ∈ D (Equiv.inv (ZMod p)) c, (d : ZMod p) = -1 / (c * y) := by
  refine ⟨Units.mk0 _ (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero hc hy)),
    ⟨y, ne, ?_⟩, rfl⟩
  change (c⁻¹ - y⁻¹) / (c - y) = -1 / (c * y)
  have hcy := sub_ne_zero.mpr ne.symm
  field_simp
  ring

/-- Choosing both endpoints away from zero and the centre realizes every ratio. -/
theorem inversion_index_ne (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) :
    m (Equiv.inv (ZMod p)) c = 1 := by
  rw [m, Subgroup.index_eq_one]
  apply top_unique
  intro u _
  have few : ({0, c, c / (u : ZMod p)} : Finset (ZMod p)).card <
      (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact Finset.card_le_three.trans_lt (by omega)
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  have ne : (u : ZMod p) * y ≠ c := by
    intro eq
    exact hy.2.2 ((eq_div_iff u.ne_zero).mpr ((mul_comm _ _).trans eq))
  obtain ⟨d, hd, ed⟩ := slope_at hc hy.1 hy.2.1
  obtain ⟨d', hd', ed'⟩ := slope_at hc (mul_ne_zero u.ne_zero hy.1) ne
  apply Subgroup.subset_closure
  refine ⟨d, hd, d', hd', Units.ext ?_⟩
  rw [Units.val_div_eq_div_val, ed, ed']
  field_simp [hy.1, u.ne_zero]

end Butson.Secant
