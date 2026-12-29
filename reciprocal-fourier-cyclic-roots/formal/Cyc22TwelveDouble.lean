module

import Mathlib.Algebra.BigOperators.Field
public import Cyc22TwelveTwoColumns

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Normalized row equation: two minority rows, the two signs at zero,
    and one sign per remaining non-hole. Neither coefficient is prescribed. -/
@[expose] def doubled (q : C22ProjectiveRoot) (C : Finset K) (h k : K) (s : K → ℂ) :
    Prop :=
  ∃ (f : K → ℂ) (a b : ℂ), (f ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) ∧
    (∀ x ∈ C, f x = 0) ∧ signal q f 0 = a + b ∧ signal q f 0 = -(a + b) ∧
    ∀ v, v ≠ 0 → v ≠ h → v ≠ k → signal q f v = s v * (a + b * phase q v)

theorem double_slots (q : C22ProjectiveRoot) {C : Finset K} {h k : K}
    (hC : 1 < C.card) (hh : h ≠ 0) (hk : k ≠ 0) (he : h ≠ k) (s : K → ℂ) :
    doubled q C h k s ↔
    ∃ f : K → ℂ, (∀ x ∈ C, f x = 0) ∧
      ∀ v, v ≠ h → v ≠ k → signal q f v = s v * (1 - phase q v) := by
  constructor
  · rintro ⟨f,a,b,hn,hf,hp,hm,hv⟩
    have hab : a+b = 0 := by
      have hz : (2 : ℂ) * (a+b) = 0 := by
        rw [two_mul, ← eq_neg_iff_add_eq_zero]
        exact hp.symm.trans hm
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have ha : a ≠ 0 := by
      intro ha
      have hb : b = 0 := by simpa [ha] using hab
      have hf0 : f = 0 := by
        apply no_blank (q := q) hC he hf
        intro v vh vk
        by_cases hz : v = 0
        · subst v
          exact hp.trans hab
        · simp [hv v hz vh vk, ha, hb]
      rcases hn with hn | hn | hn
      · exact hn hf0
      · exact hn ha
      · exact hn hb
    have hb : b = -a := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, hab])
    refine ⟨fun x => f x / a, fun x hx => by simp [hf x hx], fun v vh vk => ?_⟩
    have hdiv : signal q (fun x => f x / a) v = signal q f v / a := by
      simp only [signal, Finset.sum_div, div_mul_eq_mul_div]
    rw [hdiv, div_eq_iff ha]
    by_cases hz : v = 0
    · subst v
      rw [hp, hab, phase_zero]
      ring
    · rw [hv v hz vh vk, hb]
      ring
  · rintro ⟨f,hf,hv⟩
    have h0 : signal q f 0 = 0 := by simpa [phase_zero] using hv 0 hh.symm hk.symm
    refine ⟨f,1,-1,Or.inr (Or.inl one_ne_zero),hf,by simpa using h0,
      by simpa using h0,fun v _ vh vk => ?_⟩
    simpa [sub_eq_add_neg] using hv v vh vk

theorem dual_diff (q : C22ProjectiveRoot) (s : K → ℂ) (x : K) :
    dual q (fun v => s v * (1 - phase q v)) x =
      dual q s x - dual q s (x-1) := by
  unfold dual
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [show -((x-1)*v) = v + -(x*v) by ring, phase_add]
  ring

theorem double_four_point (q : C22ProjectiveRoot) {C : Finset K} {h k : K}
    (hC : 1 < C.card) (hh : h ≠ 0) (hk : k ≠ 0) (he : h ≠ k) (s : K → ℂ) :
    doubled q C h k s ↔
    ∃ d e : ℂ, ∀ x ∈ C, dual q s x - dual q s (x-1) =
      d * phase q (-(x*h)) + e * phase q (-(x*k)) := by
  rw [double_slots q hC hh hk he s, two_holes q C he]
  simp only [dual_diff]

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
