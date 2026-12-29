module

public import Cyc22DigitsLabelCentralFlatJetDuoOblique

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Drift jet constraints on the means and centered powers of two triples. -/
abbrev rawDrift (a d c : F) (y t : Labels) :=
  DriftJets a d c (mean t-mean y) (sqr y) (sqr t) (cub y) (cub t)

/-- Second centered power sum divided by the squared difference of means. -/
abbrev shiftedSquare (y t : Labels) := (mean t-mean y)⁻¹^2*sqr y
/-- Third centered power sum divided by the cubed difference of means. -/
abbrev shiftedCube (y t : Labels) := (mean t-mean y)⁻¹^3*cub y

variable {y t : Labels} {a d c : F}

theorem restore_power {D r K : F} {n : ℕ} (hd : D ≠ 0)
    (he : D⁻¹^n*r = K) : r = K*D^n := by
  rw [← he,mul_comm _ (D^n),← mul_assoc,← mul_pow,mul_inv_cancel₀ hd,one_pow,one_mul]

/-- These shape readings are necessary, not automatically
sufficient for the original signed cyclotomic equation. -/
theorem unit_drift (hy : Clean y) (ht : Clean t) (hs : a+d = 10)
    (h : rawDrift a d c y t) :
    let D := mean t-mean y
    let x := shiftedSquare y t
    let z := D⁻¹^2*sqr t
    let U := shiftedCube y t
    let V := D⁻¹^3*cub t
    D ≠ 0 ∧ Shape x U ∧ Shape z V ∧ DriftJets a d c 1 x z U V := by
  have hd := DriftJets.nodrop h hy ht hs
  exact ⟨hd,(shape hy).scale (inv_ne_zero hd),(shape ht).scale (inv_ne_zero hd),
    DriftJets.unit h hd⟩

theorem first_drift (hy : Clean y) (ht : Clean t) (h : rawDrift 8 2 0 y t) :
    driftRate 1 y t := by
  obtain ⟨hd,_,hz,hj⟩ := unit_drift hy ht (by decide) h
  rcases axial_read hj hz with ⟨e,_⟩|⟨e,_⟩
  · exact Or.inr (restore_power hd e)
  exact Or.inl (restore_power hd e)

theorem second_drift (hy : Clean y) (ht : Clean t) (h : rawDrift 2 8 0 y t) :
    driftRate 2 y t := by
  obtain ⟨hd,hx,_,hj⟩ := unit_drift hy ht (by decide) h
  rcases axial_flipped hj hx with ⟨_,_,e⟩|⟨_,_,e⟩
  · exact Or.inl (restore_power hd e)
  exact Or.inr (restore_power hd e)

theorem third_drift (hy : Clean y) (ht : Clean t) (h : rawDrift 5 5 1 y t) :
    driftRate 3 y t := by
  obtain ⟨hd,hx,hz,hj⟩ := unit_drift hy ht (by decide) h
  rcases slant_off hj hx hz with ⟨_,_,e,_⟩|⟨_,_,e,_⟩
  · exact Or.inl (restore_power hd e)
  exact Or.inr (restore_power hd e)

theorem fourth_drift (hy : Clean y) (ht : Clean t) (h : rawDrift 5 5 9 y t) :
    driftRate 4 y t := by
  obtain ⟨hd,hx,hz,hj⟩ := unit_drift hy ht (by decide) h
  exact restore_power hd (slant_on hj hx hz).2.2.1

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
