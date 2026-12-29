module

public import Cyc22PaleyEightNoSpareTwoCenter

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

namespace TwoCut

open FiveCut FourCut

/-- Ordered minor: the first two frequencies are −h,h in both row
layers. New keys are appended in the indicated order, without sorting. -/
abbrev pairWord (h v w : F) : Row F := ![-h,h,v,w]
/-- Determinant of the wave matrix with two fixed opposite poles. -/
abbrev detAt (q : C22ProjectiveRoot) (x : Quartet) (h v w : F) :=
  (patch q (pairWord h v w) (slots x)).det

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {x : Quartet}
  {h t : F}

theorem adjoint_entry (q : C22ProjectiveRoot) (x : Quartet) (h v w : F) :
    detAt q x h v w =
      blade (waveRow q (slots x) (-h)) (waveRow q (slots x) h)
        (waveRow q (slots x) v) (waveRow q (slots x) w) :=
  patch_blade _ _ _ _ _ _

/-- Two shared zeros give a signed pivot with the actual transform
value at t. This is not an interpolation assumption on the minors. -/
theorem pair_pivot (i : positions x = X) (s : X.card = 4)
    (a : Within X A) (l : ft q A (-h) = 0) (r : ft q A h = 0)
    (n : ft q A t ≠ 0) (v w : F) :
    ft q A t * detAt q x h v w =
      ft q A w * detAt q x h v t - ft q A v * detAt q x h w t := by
  have p : Indexed (slots x) X := by rw [← i]; exact slots_cover x
  have z := read_wave q p s a
  have u : read (A ∘ slots x) (waveRow q (slots x) t) ≠ 0 := by rwa [z]
  have alive : A ∘ slots x ≠ 0 := by
    intro b
    apply u
    rw [b]
    simp [Seven.Exterior.read]
  have b := two_pivot alive ((z (-h)).trans l) ((z h).trans r) u
    (waveRow q (slots x) v) (waveRow q (slots x) w)
  rw [z t,z w,z v,blade_flip _ _ (waveRow q (slots x) t) (waveRow q (slots x) w),
    mul_neg,← sub_eq_add_neg] at b
  rw [adjoint_entry,adjoint_entry,adjoint_entry]
  exact b

theorem Fixed.pair_zero (f : Fixed q X Y C D A B h) :
    (ft q A (-h) = 0 ∧ ft q B (-h) = 0) ∧ (ft q A h = 0 ∧ ft q B h = 0) :=
  ⟨f.toActive.shared (by rw [f.pair]; simp),f.toActive.shared (by rw [f.pair]; simp)⟩

theorem Active.positive_key (f : Active q X Y C D A B) {v : F} (e : v ∈ C \ D) :
    ft q B v = -ft q A v := by
  have u := f.w.plus v (Finset.mem_sdiff.mp e).1
  rw [ft_add,Pi.add_apply] at u
  exact eq_neg_of_add_eq_zero_right u

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
