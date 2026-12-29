module

public import Cyc22PaleyEightNoSpareTwoRows

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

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

namespace TwoCut

open FiveCut FourCut

open ThreeCut (bAt cAt)

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {x y : Quartet} {h a b c d t : F}

theorem Fixed.aligned (f : Fixed q X Y C D A B h)
    (ix : positions x = X) (iy : positions y = Y)
    (g : Probes x y h a b c d t) : Aligned x y := by
  have l : Indexed (slots x) X := by rw [← ix]; exact slots_cover x
  have r : Indexed (slots y) Y := by rw [← iy]; exact slots_cover y
  have mx : mass (slots x) = 0 := (l.mass_eq f.x).trans f.x0
  have zx : mean (slots x) = 0 := by rw [Seven.Exterior.mean,mx,zero_div]
  have zy := (g.lhs.first g.left).symm.trans zx
  have same := g.second zx zy
  have my : mass (slots y) = 0 :=
    (div_eq_zero_iff.mp zy).resolve_right (by decide : (4:F) ≠ 0)
  have z : tot Y = 0 := (r.mass_eq f.y).symm.trans my
  obtain ⟨m,i,j⟩ := pack_three f.toActive.omitted
  have s := f.totals
  rw [f.x0,z,zero_add,zero_add,← j] at s
  have u := ThreeCut.triple_zero i s
  have v := (cubic_exact u 1).mp (show (1:F) ∈ Sites m by rw [j]; exact f.miss)
  have a := ThreeCut.degrees (row_equations ix iy mx my same u j)
  obtain ⟨b,w,_,_,c⟩ := ThreeCut.forced a (three_not_pure u i)
    (by simpa only [cut3,one_pow,mul_one] using v)
  refine ⟨zx,zy,same,?_,?_⟩
  · intro e
    unfold qX at e
    rw [bAt,alpha,e,zero_div,neg_zero] at b
    exact (by decide : (0:F) ≠ 6) b
  intro e
  unfold uX at e
  have yx : cAt x = cAt y := by rw [cAt,cAt,beta,beta,e]
  have t := yx.trans w
  rcases c with r | r
  · rw [r] at t
    exact (by decide : (3:F) ≠ -3) t
  rw [r] at t
  exact (by decide : (-3:F) ≠ - -3) t

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
