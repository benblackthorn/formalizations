module

public import RFDeconeBaseChange

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : S →ₐ[ℂ] A)
  (w : I → ℂ) (hw : ∑ i, w i = 0)

theorem map_point (s : S) (x : ι → S) (L : Module.Dual ℂ E) :
    f (point P b s x L) = point P b (f s) (f ∘ x) L := by
  rw [point_apply, point_apply, map_add, map_mul, map_add, AlgHom.commutes,
    AlgHom.commutes, map_turn]

theorem map_ambientInv (C : Circuit I E) (t : S) (d : I → S) :
    f ∘ ambientInv C t d = ambientInv C (f t) (f ∘ d) := by
  funext i
  by_cases hi : i ∈ C.R
  · simp only [Function.comp_apply, ambientInv, ite_eq_left hi, map_smul, map_mul]
  · simp only [Function.comp_apply, ambientInv, ite_eq_right hi]

theorem original_natural (p : OpenChart P b w S) :
    changeOriginal P f w (toOriginal P b w hw p) =
      toOriginal P b w hw (changeChart P b f w p) := by
  apply original_ext P
  · apply LinearMap.ext
    intro L
    rw [changeOriginal_z, toOriginal_z, toOriginal_z, changeChart_s, changeChart_x,
      map_point]
  · rw [changeOriginal_h, toOriginal_h, toOriginal_h, changeChart_t, changeChart_d,
      map_ambientInv]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
