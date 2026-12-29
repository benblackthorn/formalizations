module

public import Cyc22DigitsLabelCentralFlatQuadSevenSeparate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {A B C E : Signal} {h j : F}

/-- A linear combination of actual signal words in the original coordinates. -/
@[expose] def combine (a c : ℂ) (A C : Signal) : Signal :=
  fun x => a*A x + c*C x

theorem combine_within {X : Keys} (a c : ℂ) (ha : Within X A) (hc : Within X C) :
    Within X (combine a c A C) := by
  intro x hx
  by_contra he
  have za : A x = 0 := not_ne_iff.mp fun e => he (ha x e)
  have zc : C x = 0 := not_ne_iff.mp fun e => he (hc x e)
  apply hx
  simp [combine,za,zc]

theorem combine_ft (q : C22ProjectiveRoot) (a c : ℂ) (A C : Signal) (v : F) :
    ft q (combine a c A C) v = a*ft q A v + c*ft q C v := by
  rw [ft_wave,ft_wave,ft_wave,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold combine
  ring

theorem combine_plus (q : C22ProjectiveRoot) (a c : ℂ) (A B C E : Signal) (v : F) :
    ft q (combine a c A C + combine a c B E) v =
      a * ft q (A+B) v + c * ft q (C+E) v := by
  have he : combine a c A C + combine a c B E = combine a c (A+B) (C+E) := by
    funext x
    simp only [Pi.add_apply,combine]
    ring
  rw [he,combine_ft]

theorem combine_minus (q : C22ProjectiveRoot) (a c : ℂ) (A B C E : Signal) (v : F) :
    ft q (combine a c A C - combine a c B E) v =
      a * ft q (A-B) v + c * ft q (C-E) v := by
  have he : combine a c A C - combine a c B E = combine a c (A-B) (C-E) := by
    funext x
    simp only [Pi.sub_apply,combine]
    ring
  rw [he,combine_ft]

/-- Two singular placements sharing all but one selected negative
coordinate sweep out every replacement if the first line is live
at the new coordinate. No kernel-rank hypothesis is invoked. -/
theorem pencil (w : ChannelsAt q Tᶜ Y Dᶜ J A B)
    (w' : ChannelsAt q Tᶜ Y Dᶜ (exchange J j h) C E)
    (hu : ft q (A-B) h ≠ 0) (x : F) :
    Singular q Y T D (exchange J j x) := by
  have hrest (v : F) (hv : v ∈ J.erase j) : ft q (C-E) v = 0 :=
    w'.minus v (Finset.mem_insert.mpr (.inr hv))
  have hole : ft q (C-E) h = 0 := w'.minus h (Finset.mem_insert_self _ _)
  by_cases hx : ft q (C-E) x = 0
  · refine ⟨C,E,w'.left,w'.right,w'.plus,?_,w'.nontrivial⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with he|he
    · rw [he,hx]
    exact hrest v he
  let a := ft q (C-E) x
  let c := -ft q (A-B) x
  refine ⟨combine a c A C,combine a c B E,combine_within a c w.left w'.left,
    combine_within a c w.right w'.right,?_,?_,?_⟩
  · intro v hv
    rw [combine_plus,w.plus v hv,w'.plus v hv]
    ring
  · intro v hv
    rw [combine_minus]
    rcases Finset.mem_insert.mp hv with he|he
    · rw [he]
      dsimp [a,c]
      ring
    rw [w.minus v (Finset.mem_of_mem_erase he),hrest v he]
    ring
  rintro ⟨za,zb⟩
  have bad := combine_minus q a c A B C E h
  rw [za,zb,sub_zero,hole,mul_zero,add_zero] at bad
  have z : ft q (0:Signal) h = 0 := by rw [ft_wave]; simp
  exact mul_ne_zero hx hu (bad.symm.trans z)

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
