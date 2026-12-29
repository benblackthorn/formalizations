module

public import Cyc22AdjacentEvenCenter
public import Cyc22OrbitAffineRanks

/-! Even translations as independent affine movements of the same ordered minor. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

/-- On the residue coordinate the slope is one; the parity translation is zero. -/
@[expose] def drift (a : ℕ) : C22OrbitMotion := (1, ((2 * a : ℕ) : ZMod 11))

theorem moveSite_eq_step (a : ℕ) (i : Fin 22) :
    c22OrbitMoveSite (drift a) 0 i = step a i := by
  let j := c22OrbitMoveSite (drift a) 0 i
  have hr : (j.val : ZMod 11) = ((i.val + 2 * a : ℕ) : ZMod 11) := by
    change c22OrbitResidue (c22OrbitMoveSite (drift a) 0 i) = _
    rw [c22OrbitMoveSite_residue]
    change (1 : ZMod 11) * (i.val : ZMod 11) + ((2 * a : ℕ) : ZMod 11) =
      ((i.val + 2 * a : ℕ) : ZMod 11)
    rw [one_mul, Nat.cast_add]
  have hp : (j.val : ZMod 2) = (i.val : ZMod 2) := by
    change c22OrbitParity (c22OrbitMoveSite (drift a) 0 i) = c22OrbitParity i
    rw [c22OrbitMoveSite_parity, add_zero]
  have r : j.val % 11 = (i.val + 2 * a) % 11 := by
    simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod 11 => z.val) hr
  have p : j.val % 2 = i.val % 2 := by
    simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod 2 => z.val) hp
  have bound := j.isLt
  apply Fin.ext
  change j.val = (i.val + 2 * a) % 22
  omega

theorem shift_eq_orbit (a : ℕ) (U : Shore) :
    shift a U = c22OrbitMove (drift a) 0 U := by
  apply Finset.ext
  intro x
  rw [shift, c22OrbitMove, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, moveSite_eq_step a i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (moveSite_eq_step a i).symm⟩

theorem rank_even_shift (q : C22ProjectiveRoot) (U V : Shore) (a b : ℕ) :
    (c22OrderedFourierMinor q (shift a U) (shift b V)).rank =
      (c22OrderedFourierMinor q U V).rank := by
  rw [shift_eq_orbit a U, shift_eq_orbit b V]
  exact c22OrderedFourierMinor_rank_move q (drift a) (drift b) 0 0 U V

theorem physical_shiftLoss (q : C22ProjectiveRoot) : ShiftLoss q := by
  apply shift_loss_of_rank q
  intro U V _ _ a b
  exact rank_even_shift q U V a b

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
