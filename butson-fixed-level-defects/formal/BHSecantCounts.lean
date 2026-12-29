module

public import BHSecantCountsStatement

import BHSecant
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Each return preserves the coset of the displacement from its centre.
Reflection pairs the cycles away from that centre. When the two total counts
agree, the local slope groups therefore have even index. -/

public section

namespace Butson.Secant

open Equiv Equiv.Perm

variable {p : ℕ} [Fact p.Prime] (π : Perm (ZMod p)) (c : ZMod p)

/-- The return permutation in the coordinates of the exceptional block. -/
theorem rho_apply (y : ZMod p) :
    rho π c y = 2 * c - π.symm (2 * π c - π y) := rfl

private theorem rho_centre : rho π c c = c := by
  rw [rho_apply, two_mul, two_mul, add_sub_cancel_right, π.symm_apply_apply, add_sub_cancel_right]

private theorem slope_unit {y : ZMod p} (hy : y ≠ c) :
    ∃ d ∈ D π c, (π c - π y) / (c - y) = (d : ZMod p) := by
  have hn := div_ne_zero (sub_ne_zero.mpr (π.injective.ne hy.symm)) (sub_ne_zero.mpr hy.symm)
  exact ⟨Units.mk0 _ hn, ⟨y, hy, rfl⟩, rfl⟩

private noncomputable def label (y : ZMod p) : Option ((ZMod p)ˣ ⧸ ratioGroup π c) :=
  if h : y = c then none else some ↑(Units.mk0 (c - y) (sub_ne_zero.mpr (Ne.symm h)))

private theorem label_return (y : ZMod p) : label π c (rho π c y) = label π c y := by
  by_cases hy : y = c
  · rw [hy, rho_centre]
  have hz : rho π c y ≠ c := (rho π c).injective.ne hy |>.trans_eq (rho_centre π c)
  let w := π.symm (2 * π c - π y)
  have hw : w ≠ c := by
    intro h
    apply hz
    change 2 * c - w = c
    rw [h, two_mul, add_sub_cancel_right]
  have shift (u v : ZMod p) : u - (2 * u - v) = -(u - v) := by
    rw [two_mul, add_sub_assoc, ← sub_sub, sub_self, zero_sub]
  have left : c - rho π c y = -(c - w) := shift c w
  have right : π c - π w = -(π c - π y) := by
    unfold w
    rw [π.apply_symm_apply, shift]
  obtain ⟨d, hd, ed⟩ := slope_unit π c hy
  obtain ⟨d', hd', ed'⟩ := slope_unit π c hw
  rw [label, dite_eq_right hz, label, dite_eq_right hy, Option.some.injEq,
    QuotientGroup.eq_iff_div_mem]
  refine Subgroup.subset_closure ⟨d, hd, d', hd', Units.ext ?_⟩
  rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, Units.val_div_eq_div_val,
    ← ed, ← ed', left, right]
  have h₁ := sub_ne_zero.mpr (π.injective.ne (Ne.symm hy))
  rw [div_div_div_comm, div_neg, div_self h₁, neg_div, neg_div, one_div, inv_div]

private theorem label_onto : Function.Surjective (label π c) := by
  rintro (_ | q)
  · exact ⟨c, by simp [label]⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  have hu : c - (u : ZMod p) ≠ c := by simp
  refine ⟨c - u, ?_⟩
  rw [label, dite_eq_right hu]
  congr 2
  apply Units.ext
  rw [Units.val_mk0, sub_sub_cancel]

/-- Each noncentral coset and the central fixed point require distinct cycles. -/
theorem index_lt_cycles : m π c + 1 ≤ b π c := by
  have respects (x y : ZMod p) (h : (rho π c).SameCycle x y) : label π c x = label π c y := by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply, label_return, ih]
  let f : Cycles π c → Option ((ZMod p)ˣ ⧸ ratioGroup π c) :=
    Quotient.lift (label π c) respects
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := label_onto π c q
    exact ⟨Quotient.mk _ x, rfl⟩
  rw [m, Subgroup.index_eq_card, ← Finite.card_option]
  exact Nat.card_le_card_of_surjective f onto

private theorem even_off_fixed {α : Type*} [Finite α] (t : α → α)
    (hinv : Function.Involutive t) (c : α) (hfix : ∀ x, t x = x ↔ x = c) :
    Even (Nat.card α - 1) := by
  classical
  let := Fintype.ofFinite α
  let f := hinv.toPerm t
  have hs : f.supportFinsetᶜ = {c} := by
    ext x
    rw [Finset.mem_compl, mem_supportFinset_iff, not_ne_iff, Finset.mem_singleton]
    exact hfix x
  have sq : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact Perm.ext fun x => hinv x
  have parity := card_compl_supportFinset_modEq (p := 2) (n := 1) sq
  rw [hs, Finset.card_singleton] at parity
  change 1 % 2 = Fintype.card α % 2 at parity
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  omega

/-- If a cycle contains a point and its mirror, either a point halfway round
is fixed by the first reflection or it is fixed by the second. -/
private theorem mirror_cycle {α : Type*} [Finite α] (r f : Perm α) (a : α)
    (hconj : r * f * r⁻¹ = f⁻¹) (hf : f a = a)
    (hr : ∀ x, r x = x → x = a) (hs : ∀ x, r x = f x → x = a)
    (x : α) (hx : f.SameCycle x (r x)) : x = a := by
  have slide (k : ℕ) : r ((f ^ k) x) = (f ^ k)⁻¹ (r x) := by
    have eq : r * f ^ k = (f ^ k)⁻¹ * r := by
      rw [← inv_pow, ← hconj, conj_pow, mul_assoc, inv_mul_cancel, mul_one]
    rw [← mul_apply, eq, mul_apply]
  have undo (k : ℕ) (hk : (f ^ k) x = a) : x = a := by
    apply (f ^ k).injective
    exact hk.trans ((show Function.IsFixedPt f a from hf).perm_pow k).eq.symm
  obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · apply undo k
    apply hr
    rw [slide, ← hn, pow_add, mul_apply]
    exact (f ^ k).symm_apply_apply _
  · apply undo k
    apply hs
    rw [slide, ← hn, two_mul, add_assoc, pow_add, pow_succ', mul_apply, mul_apply]
    exact (f ^ k).symm_apply_apply _

private theorem paired_cycles {α : Type*} [Finite α] (r s : Perm α) (a : α)
    (hr : Function.Involutive r) (hs : Function.Involutive s)
    (fr : ∀ x, r x = x ↔ x = a) (fs : ∀ x, s x = x ↔ x = a) :
    Even (Nat.card (Quotient (SameCycle.setoid (r * s))) - 1) := by
  let f := r * s
  have hconj : r * f * r⁻¹ = f⁻¹ := by
    have rr : r * r = 1 := Perm.ext hr
    have ss : s * s = 1 := Perm.ext hs
    unfold f
    rw [← mul_assoc r r s, rr, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_right ss]
  have hf : f a = a := by
    rw [show f = r * s from rfl, mul_apply, (fs a).mpr rfl, (fr a).mpr rfl]
  have equiv {x y : α} (h : f.SameCycle x y) : f.SameCycle (r x) (r y) := by
    have pair := h.conj (g := r)
    rwa [hconj, sameCycle_inv] at pair
  let Q := Quotient (SameCycle.setoid f)
  let turn : Q → Q := Quotient.map r (fun _ _ h => equiv h)
  have invol : Function.Involutive turn := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    change Quotient.mk (SameCycle.setoid f) (r (r x)) = Quotient.mk _ x
    rw [hr x]
  apply even_off_fixed turn invol (Quotient.mk _ a)
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  change Quotient.mk (SameCycle.setoid f) (r x) = Quotient.mk _ x ↔
    Quotient.mk (SameCycle.setoid f) x = Quotient.mk _ a
  constructor
  · intro h
    have same : f.SameCycle (r x) x := Quotient.exact h
    have only (y : α) (hy : r y = f y) : y = a := (fs y).mp (r.injective hy.symm)
    rw [mirror_cycle r f a hconj hf (fun y => (fr y).mp) only x same.symm]
  · intro h
    have same : f.SameCycle x a := Quotient.exact h
    rw [same.eq_of_right hf, (fr a).mpr rfl]

/-- Off the central fixed point, the return has an even number of cycles. -/
theorem even_noncentral (ho : Odd p) : Even (b π c - 1) := by
  have hp := (Fact.out : p.Prime).two_le
  have odd := Nat.odd_iff.mp ho
  have two : (2 : ZMod p) ≠ 0 := by
    have hd : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hd
  have fixed (a x : ZMod p) : 2 * a - x = x ↔ x = a := by
    rw [sub_eq_iff_eq_add, ← two_mul, mul_right_inj' two, eq_comm]
  let r : Perm (ZMod p) := Equiv.subLeft (2 * c)
  let s : Perm (ZMod p) := π⁻¹ * ((Equiv.subLeft (2 * π c) : Perm (ZMod p)) * π)
  apply paired_cycles r s c
  · intro x
    exact sub_sub_cancel _ _
  · intro x
    change π.symm (2 * π c - π (π.symm (2 * π c - π x))) = x
    rw [π.apply_symm_apply, sub_sub_cancel, π.symm_apply_apply]
  · exact fixed c
  · intro x
    change π.symm (2 * π c - π x) = x ↔ x = c
    rw [π.symm_apply_eq, fixed, π.injective.eq_iff]

private theorem group_square_character (ho : Odd p) (hm : Even (m π c))
    (u : (ZMod p)ˣ) (hu : u ∈ ratioGroup π c) : quadraticChar (ZMod p) u = 1 := by
  let H := ratioGroup π c
  have card := H.card_mul_index
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at card
  obtain ⟨k, hk⟩ := hm
  change H.index = k + k at hk
  rw [hk, Nat.mul_add] at card
  have odd := Nat.odd_iff.mp ho
  have half : p / 2 = Nat.card H * k := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have order : u ^ Nat.card H = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : H)))
  apply (quadraticChar_one_iff_isSquare u.ne_zero).mpr
  apply (FiniteField.isSquare_iff hchar u.ne_zero).mpr
  rw [ZMod.card, half, pow_mul, ← Units.val_pow_eq_pow_val, order, Units.val_one, one_pow]

private theorem same_character (ho : Odd p) (hm : Even (m π c))
    {x y : ZMod p} (hx : x ≠ c) (hy : y ≠ c) :
    quadraticChar (ZMod p) ((π c - π x) / (c - x)) =
    quadraticChar (ZMod p) ((π c - π y) / (c - y)) := by
  obtain ⟨d, hd, ed⟩ := slope_unit π c hx
  obtain ⟨d', hd', ed'⟩ := slope_unit π c hy
  have hu : d / d' ∈ ratioGroup π c :=
    Subgroup.subset_closure ⟨d, hd, d', hd', rfl⟩
  have h := group_square_character π c ho hm _ hu
  rw [ed, ed', ← div_mul_cancel d d', Units.val_mul, map_mul, h, one_mul]

/-- A secant shared by two centres matches their common character values. -/
private theorem affine_of_even (ho : Odd p) (hm : ∀ x, Even (m π x)) : IsAffine π := by
  apply secant_rigidity p ho π
  refine ⟨quadraticChar (ZMod p) ((π 0 - π 1) / (0 - 1)), ?_⟩
  intro x y hxy
  by_cases hx : x = 0
  · subst x
    exact same_character π 0 ho (hm 0) hxy.symm one_ne_zero
  rw [same_character π x ho (hm x) hxy.symm (Ne.symm hx)]
  rw [← neg_sub (π 0) (π x), ← neg_sub (0 : ZMod p) x, neg_div_neg_eq]
  exact same_character π 0 ho (hm 0) hx one_ne_zero

/-- Counting all singletons is an upper bound on the number of cycles. -/
theorem cycles_le : b π c ≤ p := by
  have onto : Function.Surjective (Quotient.mk (SameCycle.setoid (rho π c))) :=
    Quotient.mk_surjective
  have h := Nat.card_le_card_of_surjective _ onto
  rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h

/-- In the affine case the slope ratio subgroup is trivial. -/
theorem affine_index (ha : IsAffine π) : m π c = p - 1 := by
  obtain ⟨a, t, _, h⟩ := ha
  have unique (d : (ZMod p)ˣ) (hd : d ∈ D π c) : (d : ZMod p) = a := by
    obtain ⟨y, hy, e⟩ := hd
    rw [← e, h, h, add_sub_add_right_eq_sub, ← mul_sub, mul_div_cancel_right₀ _
      (sub_ne_zero.mpr hy.symm)]
  have trivial : ratioGroup π c = ⊥ := by
    rw [ratioGroup, Subgroup.closure_eq_bot_iff]
    rintro g ⟨d, hd, d', hd', rfl⟩
    change d / d' = 1
    exact div_eq_one.mpr (Units.ext ((unique d hd).trans (unique d' hd').symm))
  rw [m, trivial, Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units]

private theorem rational_shift :
    rationalCount π = 2 * p ^ 2 - p + (p - 1) * ∑ x, (m π x + 1) := by
  have hp := (Fact.out : p.Prime).pos
  have base : 3 * p ^ 2 - 2 * p = 2 * p ^ 2 - p + (p - 1) * p := by
    rw [Nat.sub_mul, one_mul, sq]
    have := Nat.le_mul_of_pos_right p hp
    omega
  rw [rationalCount, base, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul, mul_one, mul_add]
  ac_rfl

/-- The two printed counts coincide precisely for affine block permutations. -/
theorem comparison : Comparison := by
  intro p inst ho π
  have hp := (Fact.out : p.Prime).two_le
  have le (x : ZMod p) (_ : x ∈ Finset.univ) := index_lt_cycles π x
  have tight : realCount π = rationalCount π ↔ ∀ x, m π x + 1 = b π x := by
    rw [eq_comm, rational_shift, realCount, Nat.add_left_cancel_iff,
      mul_right_inj' (show p - 1 ≠ 0 by omega), Finset.sum_eq_sum_iff_of_le le]
    exact ⟨fun h x => h x (Finset.mem_univ x), fun h x _ => h x⟩
  have local_eq (h : realCount π = rationalCount π) (x : ZMod p) :
      m π x = b π x - 1 ∧ Even (m π x) := by
    have e := (tight.mp h) x
    have eq : m π x = b π x - 1 := by omega
    exact ⟨eq, eq.symm ▸ even_noncentral π x ho⟩
  refine ⟨fun x => ⟨index_lt_cycles π x, even_noncentral π x ho⟩, ?_, local_eq,
    ⟨fun h => affine_of_even π ho (fun x => (local_eq h x).2), ?_⟩⟩
  · rw [rational_shift, realCount]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum le)) _
  · intro h
    apply tight.mpr
    intro x
    have l := index_lt_cycles π x
    have u := cycles_le π x
    have e := affine_index π x h
    omega

end Butson.Secant
