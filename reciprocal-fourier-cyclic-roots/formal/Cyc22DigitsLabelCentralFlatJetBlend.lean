module

public import Cyc22DigitsLabelCentralFlatJetRows
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Cyc22DigitsLabelCentralFlatOne

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Weighted sum of three-entry vectors over the field. -/
@[expose] def blend (w : ι → R) (f : ι → Vec R) : Vec R :=
  fun j => ∑ x, w x * f x j

/-- Vector sum with weights modified by a selected coordinate. -/
abbrev rowMix (w : ι → R) (f g : ι → Vec R) (i : Fin 3) :=
  blend (fun x => w x * g x i) f

theorem first_blend (w : ι → R) (f : ι → Vec R) (b c : Vec R) :
    br (blend w f) b c = ∑ x, w x * br (f x) b c := by
  unfold br blend
  simp only [Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem second_blend (w : ι → R) (f : ι → Vec R) (a c : Vec R) :
    br a (blend w f) c = ∑ x, w x * br a (f x) c := by
  rw [← br_rotate,first_blend]
  exact Finset.sum_congr rfl (fun x _ => congrArg (w x * ·) (br_rotate a (f x) c))

theorem third_blend (w : ι → R) (f : ι → Vec R) (a b : Vec R) :
    br a b (blend w f) = ∑ x, w x * br a b (f x) := by
  rw [br_rotate,first_blend]
  exact Finset.sum_congr rfl (fun x _ => congrArg (w x * ·) (br_rotate (f x) a b).symm)

variable (w : ι → R) (f g : ι → Vec R)

/-- Contribution of three weighted sites to the bracket expansion. -/
abbrev strand (i j k : Fin 3) (x y z : ι) :=
  w x * g x i * (w y * g y j * (w z * g z k * br (f x) (f y) (f z)))

/-- Two-site weighted bracket contribution with one fixed vector. -/
abbrev strandTwo (a : Vec R) (i j : Fin 3) (x y : ι) :=
  w x * g x i * (w y * g y j * br a (f x) (f y))

theorem weave (i j k : Fin 3) :
    (∑ x, ∑ y, ∑ z, strand w f g i j k x y z) =
      br (rowMix w f g i) (rowMix w f g j) (rowMix w f g k) := by
  unfold rowMix
  rw [first_blend]
  simp only [second_blend]
  simp only [third_blend,strand,Finset.mul_sum]

theorem weave_two (a : Vec R) (i j : Fin 3) :
    (∑ x, ∑ y, strandTwo w f g a i j x y) =
      br a (rowMix w f g i) (rowMix w f g j) := by
  unfold rowMix
  rw [second_blend]
  simp only [third_blend,strandTwo,Finset.mul_sum]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
