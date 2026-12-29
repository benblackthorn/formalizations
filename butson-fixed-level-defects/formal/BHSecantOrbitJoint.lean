module

public import BHSecantOrbitBase

import BHSecantOrbitMotion
import BHSecantOrbitRank

/-! With all twists available, a single edge records a secant slope and two
edges through the same special frequency record a ratio of slopes. -/

public section

namespace Butson.Secant.Orbit

noncomputable section

variable {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) (c : ZMod p)

private theorem slope_formula {d : ZMod p} (hd : d ≠ 0) (u : (ZMod p)ˣ) :
    d * ((π c - π (c + u.inv * d)) / (c - (c + u.inv * d))) = entrance π c u d := by
  have e : c - (c + u.inv * d) = -(u.inv * d) := by ring
  have hn : c - (c + u.inv * d) ≠ 0 := by
    rw [e]
    exact neg_ne_zero.mpr (mul_ne_zero u⁻¹.ne_zero hd)
  rw [← mul_div_assoc, div_eq_iff hn, entrance, e]
  have h : u.val * -(u.inv * d) = -d := by rw [mul_neg, ← mul_assoc, u.val_inv, one_mul]
  rw [mul_right_comm u.val, h]
  ring

/-- A nonzero ordinary frequency d reaches exactly d times the secant slopes. -/
theorem entrance_iff {d : ZMod p} (hd : d ≠ 0) (n : ZMod p) :
    (∃ u : (ZMod p)ˣ, entrance π c u d = n) ↔ ∃ s ∈ D π c, d * s.val = n := by
  constructor
  · rintro ⟨u, rfl⟩
    let y := c + u.inv * d
    have hy : y ≠ c := by
      unfold y
      rw [add_ne_left]
      exact mul_ne_zero u⁻¹.ne_zero hd
    have hn := div_ne_zero (sub_ne_zero.mpr (π.injective.ne hy.symm))
      (sub_ne_zero.mpr hy.symm)
    exact ⟨Units.mk0 _ hn, ⟨y, hy, rfl⟩, slope_formula π c hd u⟩
  · rintro ⟨s, ⟨y, hy, e⟩, rfl⟩
    let u := Units.mk0 (d / (y - c)) (div_ne_zero hd (sub_ne_zero.mpr hy))
    have mul : u.val * (y - c) = d := div_mul_cancel₀ _ (sub_ne_zero.mpr hy)
    have ey : c + u.inv * d = y := by
      rw [← mul, ← mul_assoc, u.inv_val, one_mul, add_sub_cancel]
    exact ⟨u, by rw [← slope_formula π c hd u, ey, e]⟩

/-- Two ordinary frequencies are incident with the same special frequency
exactly when their ratio is the ratio of two secant slopes. -/
theorem two_edges_iff (d d' : (ZMod p)ˣ) :
    (∃ u v, entrance π c u d.val = entrance π c v d'.val) ↔
      ∃ s ∈ D π c, ∃ t ∈ D π c, d / d' = s / t := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨t, ht, e⟩ := (entrance_iff π c d.ne_zero _).mp ⟨u, rfl⟩
    obtain ⟨s, hs, e'⟩ := (entrance_iff π c d'.ne_zero _).mp ⟨v, h.symm⟩
    refine ⟨s, hs, t, ht, ?_⟩
    rw [div_eq_div_iff_mul_eq_mul, mul_comm s]
    exact Units.ext (e.trans e'.symm)
  · rintro ⟨s, hs, t, ht, h⟩
    rw [div_eq_div_iff_mul_eq_mul, mul_comm s] at h
    obtain ⟨u, hu⟩ := (entrance_iff π c d.ne_zero (d.val * t.val)).mpr ⟨t, ht, rfl⟩
    obtain ⟨v, hv⟩ := (entrance_iff π c d'.ne_zero (d.val * t.val)).mpr
      ⟨s, hs, congrArg Units.val h.symm⟩
    exact ⟨u, v, hu.trans hv.symm⟩

private def coset (d : ZMod p) : Option ((ZMod p)ˣ ⧸ ratioGroup π c) :=
  if hd : d = 0 then none else some ↑(Units.mk0 d hd)

private theorem coset_onto : Function.Surjective (coset π c) := by
  rintro (_ | q)
  · exact ⟨0, by simp [coset]⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨u.val, by rw [coset, dite_eq_right u.ne_zero, Units.mk0_val]⟩

private theorem common_entrance {u v : (ZMod p)ˣ} {d d' : ZMod p}
    (he : entrance π c u d = entrance π c v d') : coset π c d = coset π c d' := by
  have zero (w : (ZMod p)ˣ) (x : ZMod p) : entrance π c w x = 0 ↔ x = 0 := by
    have hn : w.inv ≠ 0 := w⁻¹.ne_zero
    rw [entrance, mul_eq_zero, or_iff_right w.ne_zero, sub_eq_zero, π.injective.eq_iff,
      add_eq_left, mul_eq_zero, or_iff_right hn]
  have eq : d = 0 ↔ d' = 0 := by rw [← zero u d, he, zero]
  by_cases hd : d = 0
  · rw [hd, eq.mp hd]
  have hd' := mt eq.mpr hd
  rw [coset, coset, dite_eq_right hd, dite_eq_right hd', Option.some.injEq,
    QuotientGroup.eq_iff_div_mem]
  apply Subgroup.subset_closure
  exact (two_edges_iff π c (Units.mk0 d hd) (Units.mk0 d' hd')).mp ⟨u, v, he⟩

private theorem coset_stable : Stable π Set.univ c (coset π c) := by
  have same (u : (ZMod p)ˣ) (d : ZMod p) :
      coset π c (leave π c 1 (entrance π c u d)) = coset π c d := by
    have hi : Function.LeftInverse (leave π c 1) (entrance π c (-1)) := leave_entrance π c 1
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective hi.injective (entrance π c u d)
    rw [← hb, hi b]
    exact common_entrance π c hb
  exact fun u _ d => ⟨same u d, same (-u) d⟩

private theorem ratio_move {f : ZMod p → ℂ} (hf : Stable π Set.univ c f)
    {s t : (ZMod p)ˣ} (hs : s ∈ D π c) (ht : t ∈ D π c) (d : (ZMod p)ˣ) :
    f (d * (s / t)).val = f d.val := by
  obtain ⟨u, v, e⟩ := (two_edges_iff π c (d * (s / t)) d).mpr
    ⟨s, hs, t, ht, mul_div_cancel_left d _⟩
  have a := (hf u (Set.mem_univ _) (d * (s / t)).val).1
  rw [e] at a
  exact a.symm.trans (hf v (Set.mem_univ _) d.val).1

private theorem group_move {f : ZMod p → ℂ} (hf : Stable π Set.univ c f)
    {g : (ZMod p)ˣ} (hg : g ∈ ratioGroup π c) :
    ∀ d : (ZMod p)ˣ, f (d * g).val = f d.val := by
  unfold ratioGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨s, hs, t, ht, rfl⟩ := h
    exact ratio_move π c hf hs ht
  | one =>
    intro d
    rw [mul_one]
  | mul g j _ _ ih ik =>
    intro d
    rw [← mul_assoc, ik, ih]
  | inv g _ ih =>
    intro d
    have e := ih (d * g⁻¹)
    rw [inv_mul_cancel_right] at e
    exact e.symm

private theorem coset_connect (f : ZMod p → ℂ) (hf : Stable π Set.univ c f)
    (d d' : ZMod p) (he : coset π c d = coset π c d') : f d = f d' := by
  by_cases hd : d = 0
  · by_cases hd' : d' = 0
    · rw [hd, hd']
    rw [coset, coset, dite_eq_left hd, dite_eq_right hd'] at he
    contradiction
  by_cases hd' : d' = 0
  · rw [coset, coset, dite_eq_right hd, dite_eq_left hd'] at he
    contradiction
  rw [coset, coset, dite_eq_right hd, dite_eq_right hd', Option.some.injEq,
    QuotientGroup.eq_iff_div_mem] at he
  have e := group_move π c hf he (Units.mk0 d' hd')
  rw [mul_comm, div_mul_cancel] at e
  exact e

/-- The exact classes are the zero frequency and one class for each slope coset. -/
def jointCode : Code π Set.univ c (Option ((ZMod p)ˣ ⧸ ratioGroup π c)) where
  label := coset π c
  onto := coset_onto π c
  stable := coset_stable π c
  connect := coset_connect π c

/-- Counting classes for all twists gives the rational expression in the prime formula. -/
theorem rational_rank : JointRank := by
  intro p _ σ
  let L (a : ZMod p) := Option ((ZMod p)ˣ ⧸ ratioGroup σ a)
  have card (a : ZMod p) : Nat.card (L a) = m σ a + 1 := by
    rw [m, Subgroup.index_eq_card]
    exact Finite.card_option
  rw [rank_of_code (V := Set.univ) (Set.mem_univ _) (L := L) (jointCode σ),
    rationalCount]
  simp only [card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, mul_one]
  rw [Nat.mul_add, Nat.sub_mul p 1 p, one_mul, sq, two_mul, show 3 = 2 + 1 from rfl,
    Nat.add_mul, one_mul]
  have hq : p ≤ p * p := Nat.le_mul_of_pos_left p (Fact.out : p.Prime).pos
  omega

end

end Butson.Secant.Orbit
