module

public import Cyc22PaleyEightNoSpareRepeatMinority

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Wave determinant for the appended row and negated quartet. -/
abbrev appendDet (q : C22ProjectiveRoot)
    (m : CentralFold.TripleJets.Labels) (t : Quartet) (x : F) :=
  (patch q (border m x) (-slots t)).det

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}
  {t : Quartet} {m : CentralFold.TripleJets.Labels}

theorem repeated (q : C22ProjectiveRoot) (m : CentralFold.TripleJets.Labels) (t : Quartet)
    {x : F} (h : x ∈ Sites m) : appendDet q m t x = 0 := by
  rw [appendDet,FiveCut.border,patch_back]
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact blade_zero _ _ _ _ (i := 0) (j := 3) (by decide) rfl
  · exact blade_zero _ _ _ _ (i := 1) (j := 3) (by decide) rfl
  exact blade_zero _ _ _ _ (i := 2) (j := 3) (by decide) rfl

/-- Contract Fourier inversion against three chosen inverse-wave
rows. The order of the fourth row stays fixed in the determinant. -/
theorem Fixed.full (f : Fixed q X C D A B)
    (m : CentralFold.TripleJets.Labels) (u : positions t ⊆ Xᶜ) :
    (∑ x, ft q (A+B) x * appendDet q m t x) = 0 := by
  have e : Within (positions t)ᶜ (A+B) :=
    fun x h => Finset.mem_compl.mpr (fun v => h (f.silent (u v)))
  have h := omitted_block (q := q) (slots_cover t) e
  let r := backRow q (slots t)
  have p : blade (r (m 0)) (r (m 1)) (r (m 2)) (0 : Row ℂ) = 0 := by
    simpa only [zero_smul,zero_mul] using
      blade_smul (r (m 0)) (r (m 1)) (r (m 2)) (0 : Row ℂ) (0 : ℂ)
  have z := congrArg (blade (r (m 0)) (r (m 1)) (r (m 2))) h
  rw [blade_sum,p] at z
  simpa only [appendDet,FiveCut.border,patch_back,r,blade_smul] using z

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
