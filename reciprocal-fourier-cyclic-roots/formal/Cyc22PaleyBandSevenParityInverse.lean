module

public import Cyc22PaleyBandSevenParityFour
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

/-- Wave sum of a signal over a given set at a scaled frequency. -/
@[expose] def send (w : Wave K) (S : Keys) (l : F) (f : F → K) (r : F) : K :=
  ∑ x ∈ S, f x * w.cell (l*r*x)

theorem inverse_one (w : Wave K) {l : F} (hl : l ≠ 0) (x y : F) (a : K) :
    (∑ r : F, a * w.cell (l*r*x) * w.cell ((-l)*y*r)) =
      if x = y then a else 0 := by
  have h : (l*x = l*y) ↔ x = y := ⟨mul_left_cancel₀ hl,congrArg _⟩
  calc
    _ = a * ∑ r : F, w.cell (r*(l*x)) * w.cell (r * -(l*y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show l*r*x = r*(l*x) by ring,show (-l)*y*r = r * -(l*y) by ring,mul_assoc]
    _ = _ := by simp only [probe_wave,h]; split <;> simp

theorem inverse_all (w : Wave K) (S : Keys) {l : F} (hl : l ≠ 0)
    (f : F → K) (y : F) :
    (∑ r : F, send w S l f r * w.cell ((-l)*y*r)) = if y ∈ S then f y else 0 := by
  simp only [send,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [inverse_one w hl]
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy,Finset.sum_eq_single_of_mem _ hy]
    · rw [ite_eq_left rfl]
    · exact fun x _ hne => ite_eq_right hne
  · rw [ite_eq_right hy]
    exact Finset.sum_eq_zero fun x hx => ite_eq_right (fun h : x = y => hy (h ▸ hx))

theorem inverse_support (w : Wave K) {R S : Keys} {l : F} (hl : l ≠ 0)
    (f : F → K) (h : ∀ r ∈ R, send w S l f r = 0) (y : F) :
    (∑ r ∈ Rᶜ, send w S l f r * w.cell ((-l)*y*r)) =
      if y ∈ S then f y else 0 := by
  rw [← inverse_all w S hl f y]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro r _ hr
  have hm : r ∈ R := by
    by_contra he
    exact hr (Finset.mem_compl.mpr he)
  rw [h r hm,zero_mul]

/-- A right-kernel witness on (R,S) gives one on (Sᶜ,Rᶜ) at the
inverse step. The two omitted shores may not be interchanged in place. -/
theorem inverse_failure (w : Wave K) {R S : Keys} {l : F} (hl : l ≠ 0)
    (h : Failure w R S l) : Failure w (Sᶜ) (Rᶜ) (-l) := by
  obtain ⟨f,⟨x,hx,hn⟩,hf⟩ := h
  have hi := inverse_support w (R := R) (S := S) hl f hf
  refine ⟨send w S l f,?_,fun y hy => (hi y).trans (ite_eq_right (Finset.mem_compl.mp hy))⟩
  by_contra hz
  have hg := hi x
  rw [ite_eq_left hx] at hg
  apply hn
  rw [← hg]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hh : send w S l f r = 0 := by
    by_contra hh
    exact hz ⟨r,hr,hh⟩
  rw [hh,zero_mul]

theorem seven_detects (w : Wave K) {R S : Keys} (hr : R.card = 7) (hs : S.card = 7)
    (he : ∀ l, l ≠ 0 → Failure w R S l) : False := by
  have hc : (Sᶜ).card = 4 := by rw [Finset.card_compl,ZMod.card,hs]
  have hd : (Rᶜ).card = 4 := by rw [Finset.card_compl,ZMod.card,hr]
  apply four_detects w hc hd
  intro l hl
  have h := inverse_failure w (neg_ne_zero.mpr hl) (he _ (neg_ne_zero.mpr hl))
  rw [neg_neg] at h
  exact h

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
