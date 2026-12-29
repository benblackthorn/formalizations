module

public import Cyc22PaleyEightNoSpareRepeatRetained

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

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}

theorem Fixed.quartic (f : Fixed q X C D A B) :
    ∃ d : F, FourRoots (rest X) 0 5 0 d := by
  obtain ⟨t,_,e⟩ := quartet f.left_four
  obtain ⟨p,r,s⟩ := f.retained
  have v : Indexed (slots t) (rest X) := by rw [← e]; exact slots_cover t
  have u (i : ℕ) : moment (rest X) i = ∑ j, (slots t j)^i := by
    rw [moment,SevenField.FiveSide.powers,← v,Finset.sum_image (v.inj f.left_four)]
  rw [u] at p r s
  simp only [pow_one] at p
  have g : mass (slots t) = 0 := p
  have a : centered (slots t) = slots t := by
    funext i
    rw [centered,Seven.Exterior.mean,g,zero_div,sub_zero]
  have b : ThreeCut.bAt t = 5 := by
    rw [ThreeCut.bAt,alpha,datum,a]
    change -((∑ j, (slots t j)^2)/2) = 5
    rw [r,neg_eq_iff_eq_neg,div_eq_iff (by decide : (2:F) ≠ 0)]
    decide
  have c : ThreeCut.cAt t = 0 := by
    rw [ThreeCut.cAt,beta,datum,a]
    change -((∑ j, (slots t j)^3)/3) = 0
    rw [s,zero_div,neg_zero]
  have y := ThreeCut.row_factor g
  rw [e,b,c] at y
  exact ⟨_,y⟩

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
