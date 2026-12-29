module

public import Cyc22SquareTenOrdered
public import Cyc22EraseFourMatrixLine
public import Cyc22EraseFourShoreWitness

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore

open RF.CyclicRootRoles.At22 renaming G → Site22

variable {q : ℂ} {A V : Finset Site22} {f g : Site22 → ℂ}

/-- No width-eleven or full-support hypothesis. -/
theorem hit_rank (q : ℂ) (A V : Finset Site22) :
    Hit q A V ↔ (subFourier q A V).rank < V.card := by
  have rr := size_identity q A V
  constructor
  · rintro ⟨f,h⟩
    have d : Module.finrank ℂ (LineKer q A V) ≠ 0 := by
      intro z
      exact clip_active h
        ((finrank_zero_iff_forall_zero (K := ℂ) (V := LineKer q A V)).mp z _)
    omega
  · intro r
    have nz : ∃ u : LineKer q A V, u ≠ 0 := by
      by_contra no
      have d : Module.finrank ℂ (LineKer q A V) = 0 :=
        (finrank_zero_iff_forall_zero (K := ℂ) (V := LineKer q A V)).mpr
          (fun u => by by_contra ne; exact no ⟨u,ne⟩)
      omega
    obtain ⟨u,hu⟩ := nz
    let z : Site22 → ℂ := fun j => if h : j ∈ V then u.val ⟨j,h⟩ else 0
    have eq : (fun j : ↥V => z j.val) = u.val := by
      funext j
      simp [z,j.property]
    have off : ∀ j, j ∉ V → z j = 0 := fun j h => by simp [z,h]
    refine ⟨z, ?_, off, ?_⟩
    · intro e
      apply hu
      apply Subtype.ext
      funext j
      exact (congrFun eq j).symm.trans (congrFun e j.val)
    · intro i hi
      have t := restricted_row (A:=A) q off (⟨i,hi⟩ : ↥A)
      rw [eq] at t
      have m : (subFourier q A V).mulVecLin u.val = 0 := u.property
      exact t.symm.trans (congrFun m ⟨i,hi⟩)

/-- A one-dimensional line cannot realize these two different original labels. -/
theorem split_label (hf : Null q A V f) (hg : Null q A V g)
    (i : Site22) (a : f i ≠ 0) (z : g i = 0) :
    (subFourier q A V).rank + 1 < V.card := by
  have lt := (hit_rank q A V).mp ⟨f,hf⟩
  by_contra no
  have d : Module.finrank ℂ (LineKer q A V) = 1 := by
    have e := size_identity q A V
    omega
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ)
    (clip q hf.off hf.ann) (clip_active hf)).mp d (clip q hg.off hg.ann)
  have rel (j : Site22) : g j = c * f j := by
    by_cases hj : j ∈ V
    · exact congrArg (fun x : LineKer q A V => x.val ⟨j,hj⟩) e.symm
    · rw [hg.off j hj,hf.off j hj,mul_zero]
  have m := (mul_eq_zero.mp ((rel i).symm.trans z)).resolve_right a
  apply hg.active
  funext j
  exact (rel j).trans (by rw [m,zero_mul]; rfl)

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
