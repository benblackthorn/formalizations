module

public import BHTranspositionStatement

import BHSecantCounts
import BHT10OrbitWeight
import BHT10PairLabels
import Mathlib.FieldTheory.Finite.Basic

/-! As the centre ranges outside the two endpoints, the slope parameter runs
through the nonidentity units. At either endpoint the slopes contain all those units. -/

public section

namespace Butson.Transposition

open Equiv Secant Finset BHT10Inversion
open BHT10.Physical (weight weight_mul all_weight oddPrime)

variable {p : ℕ} [Fact p.Prime]

local notation "σ" => (swap (0 : ZMod p) 1)

private theorem parameter_source (u : (ZMod p)ˣ) (hu : u ≠ 1) :
    ∃ x : ZMod p, x ≠ 0 ∧ x ≠ 1 ∧ (x - 1) / x = u := by
  have h : 1 - (u : ZMod p) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hu (Units.ext e.symm))
  have nz := inv_ne_zero h
  refine ⟨(1 - u : ZMod p)⁻¹, nz, ?_, ?_⟩
  · rw [Ne, inv_eq_one]
    simp
  · rw [sub_div, div_self nz, one_div, inv_inv, sub_sub_cancel]

private theorem parameter_inverse {x : ZMod p} (h : x ≠ 0) :
    (1 - (x - 1) / x)⁻¹ = x := by
  rw [sub_div, div_self h, one_div, sub_sub_cancel, inv_inv]

private theorem endpoint_slope (c : ZMod p) (hc : c = 0 ∨ c = 1) (u : (ZMod p)ˣ) (hu : u ≠ 1) :
    u ∈ D σ c := by
  rcases hc with rfl | rfl
  · obtain ⟨x, h₀, h₁, he⟩ := parameter_source u hu
    refine ⟨x, h₀, ?_⟩
    rw [swap_apply_left, swap_apply_of_ne_of_ne h₀ h₁, zero_sub, ← neg_sub x 1, neg_div_neg_eq]
    exact he
  · obtain ⟨x, h₀, h₁, he⟩ := parameter_source u⁻¹ (by simpa using hu)
    refine ⟨x, h₁, ?_⟩
    rw [swap_apply_right, swap_apply_of_ne_of_ne h₀ h₁, zero_sub, ← neg_sub x 1,
      neg_div_neg_eq, ← inv_div, he, Units.val_inv_eq_inv_val, inv_inv]

private theorem endpoint_index (hp : 5 ≤ p) (c : ZMod p) (hc : c = 0 ∨ c = 1) :
    m σ c = 1 := by
  rw [m, Subgroup.index_eq_one, Subgroup.eq_top_iff']
  intro g
  have room : ({1, g⁻¹} : Finset (ZMod p)ˣ).card < (univ : Finset (ZMod p)ˣ).card := by
    rw [card_univ, ZMod.card_units]
    exact card_le_two.trans_lt (by omega)
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card room
  simp only [mem_insert, mem_singleton, not_or] at hv
  have hgv : g * v ≠ 1 := fun e => hv.2 (eq_inv_of_mul_eq_one_right e)
  exact Subgroup.subset_closure ⟨g * v, endpoint_slope c hc _ hgv,
    v, endpoint_slope c hc _ hv.1, (mul_div_cancel_right g v).symm⟩

private theorem ordinary_slopes (hp : 5 ≤ p) {c : ZMod p} (h₀ : c ≠ 0) (h₁ : c ≠ 1)
    (t : (ZMod p)ˣ) (ht : (t : ZMod p) = (c - 1) / c) : D σ c = {1, t, t⁻¹} := by
  have at_zero : (σ c - σ 0) / (c - 0) = (t : ZMod p) := by
    rw [swap_apply_of_ne_of_ne h₀ h₁, swap_apply_left, sub_zero, ht]
  have at_one : (σ c - σ 1) / (c - 1) = (↑(t⁻¹) : ZMod p) := by
    rw [swap_apply_of_ne_of_ne h₀ h₁, swap_apply_right, sub_zero,
      Units.val_inv_eq_inv_val, ht, inv_div]
  have at_rest (y : ZMod p) (hy : y ≠ c) (y₀ : y ≠ 0) (y₁ : y ≠ 1) :
      (σ c - σ y) / (c - y) = (↑(1 : (ZMod p)ˣ) : ZMod p) := by
    rw [swap_apply_of_ne_of_ne h₀ h₁, swap_apply_of_ne_of_ne y₀ y₁,
      div_self (sub_ne_zero.mpr hy.symm), Units.val_one]
  ext d
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    by_cases y₀ : y = 0
    · subst y
      exact Or.inr (Or.inl (Units.ext (he.symm.trans at_zero)))
    by_cases y₁ : y = 1
    · subst y
      exact Or.inr (Or.inr (Units.ext (he.symm.trans at_one)))
    exact Or.inl (Units.ext (he.symm.trans (at_rest y hy y₀ y₁)))
  · rintro (rfl | rfl | rfl)
    · have room : ({c, 0, 1} : Finset (ZMod p)).card < (univ : Finset (ZMod p)).card := by
        rw [card_univ, ZMod.card]
        exact card_le_three.trans_lt (by omega)
      obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card room
      simp only [mem_insert, mem_singleton, not_or] at hy
      exact ⟨y, hy.1, at_rest y hy.1 hy.2.1 hy.2.2⟩
    · exact ⟨0, h₀.symm, at_zero⟩
    · exact ⟨1, h₁.symm, at_one⟩

private theorem slope_group {c : ZMod p} (t : (ZMod p)ˣ) (hd : D σ c = {1, t, t⁻¹}) :
    ratioGroup σ c = Subgroup.zpowers t := by
  have sub : D σ c ⊆ Subgroup.zpowers t := by
    rw [hd]
    intro d h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact (Subgroup.zpowers t).one_mem
    · exact Subgroup.mem_zpowers _
    · exact (Subgroup.zpowers t).inv_mem (Subgroup.mem_zpowers t)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨d, h, d', h', rfl⟩
    exact (Subgroup.zpowers t).div_mem (sub h) (sub h')
  · apply Subgroup.zpowers_le.mpr
    exact Subgroup.subset_closure ⟨t, by simp [hd], 1, by simp [hd], (div_one t).symm⟩

private theorem swaps_at {c : ZMod p} (h₀ : c ≠ 0) (h₁ : c ≠ 1) :
    rho σ c = swap (2 * c) (2 * c - 1) * σ := by
  ext y
  rw [rho_apply, swap_apply_of_ne_of_ne h₀ h₁, symm_swap, Perm.mul_apply]
  have h := (Equiv.subLeft (2 * c)).injective.swap_apply 0 1 (2 * c - σ y)
  simp only [Equiv.subLeft_apply, sub_zero, sub_sub_cancel] at h
  exact h.symm

private theorem identity_cycles {c : ZMod p} (h : rho σ c = 1) : b σ c = p := by
  let f : ZMod p → Cycles σ c := Quotient.mk _
  have bij : Function.Bijective f := by
    refine ⟨?_, Quotient.mk_surjective⟩
    intro x y he
    have hc : (rho σ c).SameCycle x y := Quotient.exact he
    rwa [h, Perm.sameCycle_one] at hc
  rw [b, ← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, ZMod.card]

/-- Delete one point from each swap to obtain one representative of each cycle. -/
private theorem two_swaps {u v : ZMod p} (hu : u ≠ 0) (hu' : u ≠ 1)
    (hv : v ≠ 0) (hv' : v ≠ 1) (huv : u ≠ v) :
    Perm.Disjoint (swap u v) σ ∧
    Nat.card (Quotient (Perm.SameCycle.setoid (swap u v * σ))) = p - 2 := by
  have disj : Perm.Disjoint (swap u v) σ := by
    apply Perm.disjoint_swap_swap
    simp [hu, hu', hv, hv', huv]
  refine ⟨disj, ?_⟩
  let f := swap u v * σ
  have sq : f ^ 2 = 1 := by
    rw [show f = swap u v * σ from rfl, disj.commute.mul_pow, pow_two, pow_two,
      swap_mul_self, swap_mul_self, one_mul]
  let s := ((univ : Finset (ZMod p)).erase 1).erase v
  have mem (x : ZMod p) : x ∈ s ↔ x ≠ v ∧ x ≠ 1 := by simp [s]
  let pick : s → Quotient (Perm.SameCycle.setoid f) := fun x => Quotient.mk _ x.val
  have inj : Function.Injective pick := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ eq
    have hc : f.SameCycle x y := Quotient.exact eq
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    apply Subtype.ext
    change x = y
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rwa [← two_mul, pow_mul, sq, one_pow, Perm.one_apply] at hn
    · rw [pow_succ, pow_mul, sq, one_pow, one_mul] at hn
      obtain ⟨xv, x₁⟩ := (mem x).mp hx
      obtain ⟨yv, y₁⟩ := (mem y).mp hy
      change swap u v (σ x) = y at hn
      by_cases x₀ : x = 0
      · rw [x₀, swap_apply_left, swap_apply_of_ne_of_ne hu'.symm hv'.symm] at hn
        exact (y₁ hn.symm).elim
      rw [swap_apply_of_ne_of_ne x₀ x₁] at hn
      by_cases xu : x = u
      · rw [xu, swap_apply_left] at hn
        exact (yv hn.symm).elim
      rwa [swap_apply_of_ne_of_ne xu xv] at hn
  have onto : Function.Surjective pick := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    by_cases h : x ∈ s
    · exact ⟨⟨x, h⟩, rfl⟩
    have hf : f x ∈ s := by
      rw [mem, not_and_or] at h
      change swap u v (σ x) ∈ s
      rcases h with h | h
      · rw [not_not.mp h, swap_apply_of_ne_of_ne hv hv', swap_apply_right]
        exact (mem u).mpr ⟨huv, hu'⟩
      · rw [not_not.mp h, swap_apply_right, swap_apply_of_ne_of_ne hu.symm hv.symm]
        exact (mem 0).mpr ⟨hv.symm, zero_ne_one⟩
    exact ⟨⟨f x, hf⟩, Quotient.sound (Perm.SameCycle.refl f x).apply_left⟩
  have size : s.card = p - 2 := by
    unfold s
    rw [card_erase_of_mem (by simp [hv']), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  rw [← Nat.card_eq_of_bijective pick ⟨inj, onto⟩, Nat.card_eq_fintype_card,
    Fintype.card_coe, size]

/-- In coordinates based at an endpoint, each residue above two descends by two.
Thus every cycle meets the first three residues. -/
private theorem descent {c : ZMod p} (e : Perm (ZMod p))
    (step : ∀ x, x ≠ 0 → x ≠ 1 → x ≠ 2 → rho σ c (e x) = e (x - 2)) :
    b σ c ≤ 3 := by
  let rep : Fin 3 → Cycles σ c := fun i => Quotient.mk _ (e (i.val : ZMod p))
  have reach (n : ℕ) (hn : n < p) :
      ∃ i, rep i = Quotient.mk _ (e (n : ZMod p)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n < 3
      · exact ⟨⟨n, small⟩, rfl⟩
      have avoid (k : ℕ) (hk : k < 3) : (n : ZMod p) ≠ (k : ZMod p) := by
        intro eq
        have he := congrArg ZMod.val eq
        rw [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt (by omega)] at he
        omega
      have h₀ : (n : ZMod p) ≠ 0 := by simpa using avoid 0 (by decide)
      have h₁ : (n : ZMod p) ≠ 1 := by simpa using avoid 1 (by decide)
      have h₂ : (n : ZMod p) ≠ 2 := by simpa using avoid 2 (by decide)
      obtain ⟨i, hi⟩ := ih (n - 2) (by omega) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_two, ← step _ h₀ h₁ h₂] at hi
      exact ⟨i, hi.trans (Quotient.sound (Perm.SameCycle.refl _ _).apply_left)⟩
  have onto : Function.Surjective rep := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    have he := reach (e.symm x).val (ZMod.val_lt _)
    rwa [ZMod.natCast_zmod_val, e.apply_symm_apply] at he
  have h := Nat.card_le_card_of_surjective rep onto
  rwa [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at h

private theorem endpoint_upper (c : ZMod p) (hc : c = 0 ∨ c = 1) : b σ c ≤ 3 := by
  rcases hc with rfl | rfl
  · apply descent (Equiv.refl _)
    intro x x₀ x₁ x₂
    have h : 2 - x ≠ 1 := by
      rw [Ne, sub_eq_iff_eq_add, ← one_add_one_eq_two, add_right_inj]
      exact x₁.symm
    rw [Equiv.refl_apply, Equiv.refl_apply, rho_apply, symm_swap,
      swap_apply_left, swap_apply_of_ne_of_ne x₀ x₁, mul_zero, mul_one,
      swap_apply_of_ne_of_ne (sub_ne_zero.mpr x₂.symm) h, zero_sub, neg_sub]
  · apply descent (Equiv.subLeft 1)
    intro x x₀ x₁ x₂
    have h : 1 - x ≠ 1 := by simpa using x₀
    have k : x - 1 ≠ 1 := by rwa [Ne, sub_eq_iff_eq_add, one_add_one_eq_two]
    rw [subLeft_apply, subLeft_apply, rho_apply, symm_swap, swap_apply_right,
      swap_apply_of_ne_of_ne (sub_ne_zero.mpr x₁.symm) h, mul_zero, mul_one, zero_sub,
      neg_sub, swap_apply_of_ne_of_ne (sub_ne_zero.mpr x₁) k,
      sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm]

private theorem ordinary_disjoint (hp : 5 ≤ p) {c : ZMod p} (h₀ : c ≠ 0) (h₁ : c ≠ 1)
    (hc : 2 * c ≠ 1) : Perm.Disjoint (swap (2 * c) (2 * c - 1)) σ ∧ b σ c = p - 2 := by
  have two := oddPrime (show 2 < p by omega)
  have hv : 2 * c - 1 ≠ 1 := by
    rw [Ne, sub_eq_iff_eq_add, one_add_one_eq_two]
    exact fun h => h₁ (mul_left_cancel₀ two (h.trans (mul_one _).symm))
  unfold b Cycles
  rw [swaps_at h₀ h₁]
  exact two_swaps (mul_ne_zero two h₀) hc (sub_ne_zero.mpr hc) hv (Ne.symm (by simp))

/-- Local counts at the endpoints, midpoint and other centres of the transposition. -/
theorem local_counts : LocalCounts := by
  intro p inst hp
  dsimp only
  constructor
  · intro c hc
    have hm := endpoint_index hp c hc
    have upper := endpoint_upper c hc
    have lower := index_lt_cycles (swap 0 1) c
    have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have parity := Nat.even_iff.mp (even_noncentral (swap 0 1) c odd)
    exact ⟨by omega, hm⟩
  · intro c h₀ h₁
    refine ⟨swaps_at h₀ h₁, ?_, ordinary_disjoint hp h₀ h₁, ?_⟩
    · intro hc
      have eq : swap (2 * c) (2 * c - 1) = swap 0 1 := by rw [hc, sub_self, swap_comm]
      exact ⟨eq, identity_cycles (by rw [swaps_at h₀ h₁, eq, swap_mul_self])⟩
    · let t := Units.mk0 ((c - 1) / c) (div_ne_zero (sub_ne_zero.mpr h₁) h₀)
      have slopes := ordinary_slopes hp h₀ h₁ t rfl
      have group := slope_group t slopes
      refine ⟨t, rfl, slopes, group, ?_⟩
      rw [m, group, Subgroup.index_eq_card]
      exact (weight_mul t).trans (ZMod.card_units p)

private theorem split_endpoints (f : ZMod p → ℕ) :
    (∑ c, f c) = f 0 + (f 1 + ∑ c ∈ (univ.erase 0).erase 1, f c) := by
  rw [add_sum_erase _ _ (by simp), add_sum_erase _ _ (mem_univ _)]

private theorem cycle_sum (hp : 5 ≤ p) : (∑ c, b σ c) = p ^ 2 - 4 * p + 12 := by
  let s := ((univ : Finset (ZMod p)).erase 0).erase 1
  have size : s.card = p - 2 := by
    unfold s
    rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  let a := (2 : ZMod p)⁻¹
  have two := oddPrime (show 2 < p by omega)
  have ha : 2 * a = 1 := mul_inv_cancel₀ two
  have a₀ : a ≠ 0 := inv_ne_zero two
  have a₁ : a ≠ 1 := by
    intro e
    rw [e, mul_one, ← one_add_one_eq_two] at ha
    exact one_ne_zero (add_left_cancel (ha.trans (add_zero _).symm))
  have amem : a ∈ s := by simp [s, a₀, a₁]
  have local_data := local_counts p hp
  have mid := ((local_data.2 a a₀ a₁).2.1 ha).2
  have other : (∑ c ∈ s.erase a, b σ c) = (p - 3) * (p - 2) := by
    have rest (x : ZMod p) (hx : x ∈ s.erase a) : b σ x = p - 2 := by
      simp only [s, mem_erase, mem_univ, and_true] at hx
      have hmid : 2 * x ≠ 1 := fun e => hx.1 (mul_left_cancel₀ two (e.trans ha.symm))
      exact ((local_data.2 x hx.2.2 hx.2.1).2.2.1 hmid).2
    rw [sum_congr rfl rest, sum_const, card_erase_of_mem amem, size, smul_eq_mul]
    rfl
  rw [split_endpoints, (local_data.1 0 (Or.inl rfl)).1, (local_data.1 1 (Or.inr rfl)).1,
    ← add_sum_erase s _ amem, mid, other]
  have bound : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp
  rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub, sq]
  omega

private theorem index_sum (hp : 5 ≤ p) :
    (∑ c, m σ c) = gamma (p - 1) - p + 3 ∧ p ≤ gamma (p - 1) := by
  let s := ((univ : Finset (ZMod p)).erase 0).erase 1
  let r := (univ : Finset (ZMod p)ˣ).erase 1
  have local_data := local_counts p hp
  have nodes (x : ZMod p) (hx : x ∈ s) : x ≠ 0 ∧ x ≠ 1 := by
    simp only [s, mem_erase, mem_univ, and_true] at hx
    exact hx.symm
  have param (x : ZMod p) (hx : x ∈ s) :
      ∃ t : (ZMod p)ˣ, (t : ZMod p) = (x - 1) / x ∧ m σ x = weight t := by
    obtain ⟨x₀, x₁⟩ := nodes x hx
    obtain ⟨t, ht, _, hg, _⟩ := (local_data.2 x x₀ x₁).2.2.2
    exact ⟨t, ht, by rw [m, hg, Subgroup.index_eq_card]; rfl⟩
  choose u hu hw using param
  have inverse (x) (hx : x ∈ s) : (1 - (u x hx : ZMod p))⁻¹ = x := by
    rw [hu, parameter_inverse (nodes x hx).1]
  have sum : (∑ c ∈ s, m σ c) = ∑ t ∈ r, weight t := by
    refine sum_bij u ?_ ?_ ?_ hw
    · intro x hx
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro e
      have h := inverse x hx
      rw [e, Units.val_one, sub_self, inv_zero] at h
      exact (nodes x hx).1 h.symm
    · intro x hx y hy e
      exact (inverse x hx).symm.trans (by rw [e, inverse y hy])
    · intro t ht
      obtain ⟨x, x₀, x₁, xt⟩ := parameter_source t (mem_erase.mp ht).1
      exact ⟨x, by simp [s, x₀, x₁], Units.ext (by rw [hu, xt])⟩
  have whole := all_weight (ZMod p)ˣ
  rw [ZMod.card_units, ← add_sum_erase _ _ (mem_univ 1)] at whole
  have first := weight_mul (1 : (ZMod p)ˣ)
  rw [orderOf_one, mul_one, ZMod.card_units] at first
  have occupied : r.Nonempty := by
    rw [← Finset.card_pos, show r = univ.erase 1 from rfl, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card_units]
    omega
  have pos : 0 < ∑ t ∈ r, weight t := sum_pos (fun _ _ => Finite.card_pos) occupied
  change weight (1 : (ZMod p)ˣ) + (∑ t ∈ r, weight t) = _ at whole
  rw [split_endpoints, (local_data.1 0 (Or.inl rfl)).2, (local_data.1 1 (Or.inr rfl)).2,
    sum]
  omega

/-- Finite sums and the dephased expressions for the exceptional transposition. -/
theorem totals : Totals := by
  intro p inst hp
  have hb := cycle_sum hp
  obtain ⟨hm, hg⟩ := index_sum hp
  have bound : 5 * p ≤ p ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right p hp
  refine ⟨hb, hm, ?_, ?_⟩
  · rw [realCount, hb, mul_add, mul_add]
    omega
  · have shift : (p - 1) * (gamma (p - 1) + 2) =
        (p - 1) * (gamma (p - 1) - p + 3) + (p - 1) * (p - 1) := by
      rw [← mul_add]
      exact congrArg ((p - 1) * ·) (by omega)
    have square : (p - 1) * (p - 1) = p ^ 2 - 2 * p + 1 := by
      rw [sq] at bound
      rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one, sq]
      omega
    rw [rationalCount, hm, shift, square]
    omega

end Butson.Transposition
