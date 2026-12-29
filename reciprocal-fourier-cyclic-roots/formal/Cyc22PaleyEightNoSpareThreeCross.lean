module

public import Cyc22PaleyEightNoSpareThreePivot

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

namespace ThreeCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {x y : Row F} {m : CentralFold.TripleJets.Labels} {v w : F}

/-- Compare the two actual positive layers at two of the three
additional keys. No rank or cofactor ratio is supplied as a premise. -/
theorem Panels.cross (f : Panels X Y C D)
    (h : ChannelsAt q X Y C D A B) (i : Indexed x X) (j : Indexed y Y)
    (e : Sites m = D) (r : v ∈ C \ D) (s : w ∈ C \ D) :
    minor q x m v * minor q y m w = minor q x m w * minor q y m v := by
  obtain ⟨a,b⟩ := f.both_live h
  obtain ⟨l,t⟩ := f.separate h
  have u := transform_pivot i f.x h.left a l e v w
  have p := transform_pivot j f.y h.right b t e v w
  have signs {z : F} (k : z ∈ C \ D) : ft q B z = - ft q A z := by
    have o := h.plus z (Finset.mem_sdiff.mp k).1
    rw [ft_add,Pi.add_apply] at o
    linear_combination o
  rw [signs r,signs s,neg_mul,neg_mul,neg_inj] at p
  apply mul_left_cancel₀ (away_three h.left a f.x l f.d (Finset.mem_sdiff.mp r).2)
  linear_combination minor q x m v * p - minor q y m v * u

/-- Put the same two normalization factors into both products. -/
theorem normalize_products {a b c d u t : ℂ} (h : a*b = c*d) :
    (a*u)*(b*t) = (c*u)*(d*t) := by
  linear_combination u*t*h

theorem mass_border (m : CentralFold.TripleJets.Labels) (v : F) :
    mass (border m v) = center3 m + v := by
  rw [mass,Fin.sum_univ_four]; rfl

/-- Cross-product identity for two quartet minors at two appended sites. -/
abbrev Cross (q : C22ProjectiveRoot) (x y : Quartet)
    (m : CentralFold.TripleJets.Labels) (v w : F) :=
  minor q (slots x) m v * minor q (slots y) m w =
    minor q (slots x) m w * minor q (slots y) m v

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
