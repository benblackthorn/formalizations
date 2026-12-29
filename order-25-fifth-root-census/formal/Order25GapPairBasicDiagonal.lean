module

public import Order25GapPairBasicReset
import Order25LinesEntries

public section

/- Second positive Fourier frame, now in the two original base labels.
   Diagonalization on the full 625 ordered sites. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_sub)
open Spectral (Grid unroll action)
open scoped ComplexConjugate

/-- The character of the cross pairing of the outer coordinates and the frequency pair. -/
@[expose]
def diagValue (i : Grid) : ℂ := tone (i.1.1*i.2.2+i.1.2*i.2.1)
/-- The diagonal matrix of the character values for the constant-profile translation. -/
@[expose]
def diagonal : Spectral.Mat := Matrix.diagonal diagValue

theorem diag_apply (x : Spectral.Vector) (i : Grid) :
    action diagonal x i = diagValue i*x i := by
  change (∑ j, Matrix.diagonal diagValue i j*x j) = _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal]
  · intro j _ ne
    simp [Matrix.diagonal,Ne.symm ne]
  · simp

/-- For each frequency pair, synthesize the outer coordinates by a second Fourier transform. -/
def second : Spectral.Vector ≃ₗ[ℂ] Modes where
  toFun x a p := wave (fun t => x (t,p)) a
  invFun x i := analyse (fun a => x a i.2) i.1
  left_inv x := by
    funext i
    exact analyse_wave (fun t => x (t,i.2)) i.1
  right_inv x := by
    funext a p
    exact wave_analyse (fun t => x t p) a
  map_add' x y := by
    funext a p
    change wave (fun t => x (t,p)+y (t,p)) a =
      wave (fun t => x (t,p)) a+wave (fun t => y (t,p)) a
    simp only [wave,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext a p
    change wave (fun t => c*x (t,p)) a = c*wave (fun t => x (t,p)) a
    unfold wave
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

theorem shifted_wave (x : Spectral.Vector) :
    second (action diagonal x) = translate (second x) := by
  funext a p
  change wave (fun t => action diagonal x (t,p)) a = wave (fun t => x (t,p)) (pt a p 1)
  unfold wave
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [diag_apply,← mul_assoc]
  unfold diagValue
  rw [← tone_add]
  exact congrArg (fun v => tone v*x (t,p)) (by simp only [dot,pt]; ring)

theorem on_grid (T : PhaseTable) (x : Spectral.Vector) :
    unroll (action (angular phase (letter basic T) 1) x) =
      actOn (H basic T) (unroll x) := by
  let D := letter basic T
  have cell (i j : Grid) : angular phase (letter basic T) 1 i j =
      rectangle (H basic T) i.1 i.2 j.1 j.2 := by
    rw [positive_angle]
    change (25:ℂ)⁻¹ * tone (1 *
      (D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2)) =
      tone (D i.1 j.2) * tone (D j.1 i.2) *
        conj (tone (D i.1 i.2) * tone (D j.1 j.2)) / 25
    have angle : D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2 =
        (D i.1 j.2 + D j.1 i.2) - (D i.1 i.2 + D j.1 j.2) := by ring
    rw [one_mul,angle,tone_sub,tone_add,tone_add,div_eq_mul_inv]
    exact mul_comm _ _
  apply Matrix.ext
  intro i j
  change (∑ y : Grid, angular phase (letter basic T) 1 (i,j) y * x y) = _
  simp only [cell]
  rw [Fintype.sum_prod_type]; rfl

/-- Take the inner Fourier transform, remove the phase potential and transform the outer indices. -/
def reader (T : PhaseTable) : Spectral.Vector ≃ₗ[ℂ] Spectral.Vector :=
  unroll.trans (frame.symm.trans ((straighten T).trans second.symm))

theorem diagonalized {T : PhaseTable} (zero : ∀ a p, bill T a p = 0) :
    (angular phase (letter basic T) 1).charpoly = diagonal.charpoly := by
  apply Spectral.transfer _ _ (reader T)
  intro x
  have read (v : Spectral.Vector) : second (reader T v) = straighten T (pack (unroll v)) :=
    second.apply_symm_apply _
  have e := ordered basic T (pack (unroll x))
  rw [unpack_pack] at e
  apply second.injective
  rw [read,shifted_wave,read,on_grid,e,pack_unpack,conjugate zero]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.General.UniformCase
end
