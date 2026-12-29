module

public import Cyc22DigitsLabelCentralFlatJetDelayShape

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

theorem plane_factors (x : Labels) (h : total x = 0) (a : F) :
    6*a^3 - 3*pw x 2*a - 2*pw x 3 = 6*(a-x 0)*(a-x 1)*(a-x 2) := by
  rw [plane_of_total h]
  simp [pw,plane]; ring

theorem lifted_factors (x : Labels) (a : F) :
    6*(a-mean x)^3 - 3*sqr x*(a-mean x) - 2*cub x =
      6*(a-x 0)*(a-x 1)*(a-x 2) := by
  rw [sqr,cub,plane_factors _ (centre_total x)]
  have he (i : Fin 3) : a-mean x-centred x i = a-x i := by unfold centred; ring
  rw [he,he,he]

theorem recover_sites {x y : Labels} (hm : mean x = mean y)
    (hq : sqr x = sqr y) (hu : cub x = cub y) : Sites x = Sites y := by
  ext a
  have hz : (6 : F) ≠ 0 := by decide
  have hh (t : Labels) : a ∈ Sites t ↔
      6*(a-mean t)^3 - 3*sqr t*(a-mean t) - 2*cub t = 0 := by
    rw [lifted_factors]
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,hz,
      false_or,sub_eq_zero,or_assoc]
  rw [hh,hh,hm,hq,hu]

theorem delay_labels (e : Bool) :
    Clean (displaced e) ∧ Clean (mirror1 (displaced e)) ∧
    mean (displaced e) = 0 ∧ mean (mirror1 (displaced e)) = 1 ∧
    sqr (displaced e) = 3 ∧ sqr (mirror1 (displaced e)) = 3 ∧
    cub (displaced e) = (if e then 4 else -4) ∧
    cub (mirror1 (displaced e)) = -cub (displaced e) := by
  cases e <;> decide

theorem delay_contradiction (q : C22ProjectiveRoot)
    {y t : Labels} (hy : Clean y) (ht : Clean t) (hm : mean y = 0)
    (hδ : mean t = 0 ∨ mean t = 1)
    (hz : signedBorder delayed y t 0 1 = 0) : False := by
  have h := jets_of_border hy ht hm hz
  rcases hδ with hd|hd
  · exact delay_centre hy ht h hd
  obtain ⟨h₁,h₂,h₃,hu⟩ := delay_choice hy ht h hd
  obtain ⟨e,he⟩ : ∃ e : Bool, cub y = if e then 4 else -4 := by
    exact hu.elim (fun h' => ⟨true,h'⟩) (fun h' => ⟨false,h'⟩)
  obtain ⟨hx,hs,hx₀,hs₀,hx₂,hs₂,hx₃,hs₃⟩ := delay_labels e
  have hY := recover_sites (hx₀.trans hm.symm) (hx₂.trans h₁.symm) (hx₃.trans he.symm)
  have hT := recover_sites (hs₀.trans hd.symm) (hs₂.trans h₂.symm)
    (hs₃.trans ((congrArg Neg.neg (hx₃.trans he.symm)).trans h₃.symm))
  exact delay_blocked q e (rename_zero hx hs hY hT hz)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
