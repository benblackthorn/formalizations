module

public import Cyc22EraseFourMatrixLine
public import Cyc22EraseFourForward
public import Cyc22SquareLast

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
open scoped BigOperators Classical
open Sound Short

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

/-- The result lives on all 22 original labels. Coordinates outside V are zero. -/
theorem original_kernel (size : V.card = 11) (ten : (subFourier q A V).rank = 10) :
    ∃ f : G → ℂ, Null q A V f := by
  have nz : ∃ u : LineKer q A V, u ≠ 0 := by
    by_contra no
    have d : Module.finrank ℂ (LineKer q A V) = 0 :=
      (finrank_zero_iff_forall_zero (K := ℂ) (V := LineKer q A V)).mpr
        (fun u => by by_contra ne; exact no ⟨u,ne⟩)
    exact Nat.zero_ne_one (d.symm.trans (dimension size ten))
  obtain ⟨u,hu⟩ := nz
  let f : G → ℂ := fun j => if h : j ∈ V then u.val ⟨j,h⟩ else 0
  have eq : (fun j : ↥V => f j.val) = u.val := by
    funext j
    simp [f,j.property]
  have off : ∀ j, j ∉ V → f j = 0 := fun j h => by simp [f,h]
  refine ⟨f, ?_, off, ?_⟩
  · intro e
    apply hu
    apply Subtype.ext
    funext j
    exact (congrFun eq j).symm.trans (congrFun e j.val)
  · intro i hi
    have t := restricted_row (A:=A) q off (⟨i,hi⟩ : ↥A)
    rw [eq] at t
    have z : (subFourier q A V).mulVecLin u.val = 0 := u.property
    exact t.symm.trans (congrFun z ⟨i,hi⟩)

theorem forced_scalar (size : V.card = 11) (ten : (subFourier q A V).rank = 10)
    (h : Null q A V f) {g : G → ℂ} (off : ∀ j, j ∉ V → g j = 0)
    (ann : ∀ i ∈ A, atRow q g i = 0) : ∃ c : ℂ, ∀ j, g j = c * f j := by
  have d := dimension size ten
  obtain ⟨c,e⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℂ)
    (clip q h.off h.ann) (clip_active h)).mp d (clip q off ann)
  refine ⟨c,fun j => ?_⟩
  by_cases hj : j ∈ V
  · exact congrArg (fun x : LineKer q A V => x.val ⟨j,hj⟩) e.symm
  · rw [off j hj,h.off j hj,mul_zero]

/-- A forbidden zero for this vector persists for any candidate full-support pair. -/
theorem excluded (size : V.card = 11) (active : ∃ j, f j ≠ 0)
    (off : ∀ i, i ∉ V → f i = 0) (ann : ∀ i ∈ A, atRow q f i = 0)
    (bad : (∃ i ∈ V, f i = 0) ∨ (∃ i, i ∉ A ∧ atRow q f i = 0)) : Reject q A V := by
  have h : Null q A V f := by
    obtain ⟨j,hj⟩ := active
    exact ⟨fun eq => hj (congrFun eq j),off,ann⟩
  refine ⟨positive_loss size h, ?_⟩
  intro ten live
  obtain ⟨_,g,_,hg,_,tg⟩ := live
  have goff (i : G) (hi : i ∉ V) : g i = 0 := by
    by_contra ne
    exact hi ((hg i).mp ne)
  have gann (i : G) (hi : i ∈ A) : atRow q g i = 0 := by
    by_contra ne
    exact (tg i).mp ne hi
  obtain ⟨c,same⟩ := forced_scalar size ten h goff gann
  rcases bad with ⟨i,hi,z⟩ | ⟨i,hi,z⟩
  · apply (hg i).mpr hi
    rw [same,z,mul_zero]
  · apply (tg i).mpr hi
    change atRow q g i = 0
    rw [scale_row same,z,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Direct
end
