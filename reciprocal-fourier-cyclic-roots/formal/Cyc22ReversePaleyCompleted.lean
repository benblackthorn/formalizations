module

public import Cyc22ReversePaleySigns

/-! The positive class extends the original minority by exactly one of the holes. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_neg → tone_opp

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_minus → tone_neg

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem word_dir (e t : F) : tone (t-e) = -word e t := by
  rw [word,show t-e = -(e-t) by ring,tone_opp]

theorem centred_labels :
    P.image (fun x : F => 2*x-1) = insert 1 short := by
  have a : (2:F)*1-1=1 := by ring
  have b : (2:F)*3-1=5 := by ring
  have c : (2:F)*4-1= -4 := by decide
  have d : (2:F)*5-1= -2 := by decide
  have e : (2:F)*(-2)-1= -5 := by ring
  ext x
  simp only [P,short,Finset.image_insert,Finset.image_singleton,a,b,c,d,e,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

/-- Sum of the phases on the selected subset at twice the scale. -/
noncomputable abbrev period (q : C22ProjectiveRoot) (k u : F) : ℂ :=
  ∑ x ∈ P, phase q (2*k) (u*x)

theorem completed (q : C22ProjectiveRoot) (k u : F) :
    phase q k u + kernelY q k short u = phase q k (-u)*period q k u := by
  have hi : Function.Injective (fun x : F => 2*x-1) := by
    intro x y h
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    linear_combination h
  have hj : (1 : F) ∉ short := by decide
  calc
    _ = ∑ x ∈ insert (1 : F) short, phase q k (u*x) := by
      rw [Finset.sum_insert hj,mul_one]; rfl
    _ = _ := by
      rw [← centred_labels,Finset.sum_image hi.injOn,period,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [phase,SevenField.FiveSide.chi,← capWave_add]
      congr 1
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
