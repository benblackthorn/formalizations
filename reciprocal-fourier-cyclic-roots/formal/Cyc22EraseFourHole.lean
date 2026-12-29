module

public import Cyc22EraseFourSignal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

variable {q : ℂ} {w : MapKey} {p : LayerPair} {M : Finset Key} {y z : Line}

/-- Sum of both Fourier values at the missing unit position. -/
@[expose] def hole (q : ℂ) (w : MapKey) (y z : Line) : ℂ := ft q w y 1 + ft q w z 1

/-- Sum of waves at affine combinations of two field coordinates. -/
@[expose] def phase (q : ℂ) (w : MapKey) (M : Finset Key) (h i : Key) : ℂ :=
  ∑ t ∈ M, Sound.wave q w ((1-fld t)*fld h + fld t*fld i)

theorem Signal.inverse (a : Signal q w M p y z) (hq : IsPrimitiveRoot q 22) (h : Key) :
    11 * (y (fld h) + z (fld h)) = hole q w y z * Sound.wave q w (-fld h) +
      2 * ∑ t ∈ M, ft q w z (fld t) * Sound.wave q w (fld t * (-fld h)) := by
  let term : Key → ℂ :=
    fun t => (ft q w y (fld t) + ft q w z (fld t)) * Sound.wave q w (fld t * (-fld h))
  calc
    _ = Sound.back q w (ft q w (fun x => y x + z x)) (fld h) := (back_ft hq _ _ _).symm
    _ = ∑ t : Key, term t := by
      simp only [Sound.back, ft_sum]; rfl
    _ = ∑ t ∈ insert 1 M, term t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      unfold term
      rw [a.long t ht, zero_mul]
    _ = _ := by
      rw [Finset.sum_insert a.labels.one, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · change (ft q w y 1 + ft q w z 1) * Sound.wave q w (1 * (-fld h)) = _
        rw [one_mul, hole]
      · apply Finset.sum_congr rfl
        intro t ht
        unfold term
        rw [sub_eq_zero.mp (a.short t ht), ← two_mul, mul_assoc]

/-- Multiply by ψ(h) on the physical row, without translating the narrow keys. -/
theorem phase_sum (hq : IsPrimitiveRoot q 22) (w : MapKey) (M : Finset Key)
    (z : Line) (h : Key) :
    (∑ t ∈ M, ft q w z (fld t) * Sound.wave q w (fld t * (-fld h))) * Sound.wave q w (fld h) =
    ∑ i : Key, z (fld i) * phase q w M h i := by
  calc
    _ = ∑ t ∈ M, ∑ i : Key, z (fld i) * Sound.wave q w ((1-fld t)*fld h + fld t*fld i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      unfold ft
      simp only [Finset.sum_mul]
      change (∑ i : Key, z (fld i) * Sound.wave q w (fld t * fld i) *
        Sound.wave q w (fld t * (-fld h)) * Sound.wave q w (fld h)) = _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, mul_assoc, ← wave_add hq, ← wave_add hq]
      exact congrArg (fun x => z (fld i) * Sound.wave q w x) (by ring)
    _ = _ := by rw [Finset.sum_comm]; simp only [phase, Finset.mul_sum]

theorem Signal.row (a : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (h : Key) (hh : h ∈ p.1) :
    2 * (∑ i : Key, z (fld i) * phase q w M h i) + hole q w y z =
      11 * Sound.wave q w (fld h) * z (fld h) := by
  have e := congrArg (fun u => u * Sound.wave q w (fld h)) (a.inverse hq h)
  have cancel : Sound.wave q w (-fld h) * Sound.wave q w (fld h) = 1 := by
    rw [← wave_add hq, neg_add_cancel, wave_zero]
  change 11 * (y (fld h) + z (fld h)) * Sound.wave q w (fld h) =
    (hole q w y z * Sound.wave q w (-fld h) +
      2 * ∑ t ∈ M, ft q w z (fld t) * Sound.wave q w (fld t * (-fld h))) *
        Sound.wave q w (fld h) at e
  rw [a.missing h hh, zero_add, add_mul, mul_assoc (hole q w y z), cancel, mul_one,
    mul_assoc (2 : ℂ), phase_sum hq] at e
  rw [add_comm] at e
  exact e.symm.trans (by ring)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
