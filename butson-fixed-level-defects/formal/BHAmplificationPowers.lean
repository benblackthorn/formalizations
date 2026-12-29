module

public import BHT11AmplifyStatement
import BHAmplificationSolution
public import BHT1TensorStatement
import BHAmplificationRational
import BHClockIndexTransport
import BHMainPlantBox
import BHMainPhysicalRanks

public section

/-! Induction on the literal word tensor, splitting off its first letter. -/

noncomputable section
namespace BHT11Amplify
open BHMain.Exceptional
open BHT1TensorStatement (power)
open Butson.ClockPlacement (pull full_rank)
open Butson.SheetMeasure.Physical (balanced_tensor)

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]
variable {H : Matrix I I ℂ}

/-- Products of rational tangent basis vectors are linearly independent. -/
theorem rational_product [Nonempty I] (hH : hadamard H) (A : Matrix J J ℂ) :
    rational H * rational A ≤ rational (product H A) := by
  let B := fun p : Slot H × Slot A => weave (rationalBasis H p.1) (rationalBasis A p.2)
  have hi : LinearIndependent ℚ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e
    rintro ⟨i, j⟩
    have d := congrArg ((pair (dual A j)).comp (contract hH (dual H i))) e
    simp only [B, Fintype.sum_prod_type, map_sum, map_smul, LinearMap.comp_apply,
      contract_weave, dual_basis, smul_eq_mul, map_zero] at d
    simpa using d
  have d := hi.fintype_card_le_finrank
  rw [Fintype.card_prod, slot_count, slot_count] at d
  rw [show rational (product H A) = _ from full_space (Rat.castHom ℂ) (product H A)]
  exact d

private theorem split_power (σ : F →+* ℂ) (H : Matrix I I ℂ) (r : ℕ) :
    full σ (power H (r+1)) = full σ (product H (power H r)) := by
  let e := (Fin.consEquiv (fun _ : Fin (r+1) => I)).symm
  let A := product H (power H r)
  have eq : power H (r+1) = pull ℂ e A := by
    apply Matrix.ext
    intro i j
    exact Fin.prod_univ_succ (fun t => H (i t) (j t))
  rw [eq, full_space, full_space]
  exact full_rank e σ A

variable [Nonempty I]

/-- The rational full defect of the word tensor grows at least multiplicatively. -/
theorem rational_power (hH : hadamard H) (r : ℕ) :
    rational H ^ r ≤ rational (power H r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact full_pos (Rat.castHom ℂ) (power H 0)
  | succ r ih =>
    rw [pow_succ', show rational (power H (r+1)) = _ from
      split_power (Rat.castHom ℂ) H r]
    exact (Nat.mul_le_mul_left _ ih).trans (rational_product hH (power H r))

/-- The tensor-power consequence of the general amplification inequality. -/
theorem power_gap (hH : hadamard H) (r : ℕ) :
    gap (power H r) ≥ r * rational H ^ (r-1) * gap H := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : hadamard (power H r) :=
      BHMain.Physical.actual_hadamard (balanced_tensor (BHMain.Box.balanced hH) r)
    have hs : gap (power H (r+1)) = gap (product H (power H r)) := by
      unfold gap rational
      rw [split_power, split_power]
    rw [hs]
    refine le_trans ?_ (amplification hH hp)
    calc
      _ = rational H * (r * rational H ^ (r-1) * gap H) + rational H ^ r * gap H := by
        cases r with
        | zero => simp
        | succ r =>
          simp only [Nat.succ_sub_one, pow_succ]
          ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ ih)
        (Nat.mul_le_mul_right _ (rational_power hH r))

end BHT11Amplify
