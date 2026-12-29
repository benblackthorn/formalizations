module

public import Mathlib.Data.ZMod.Basic
public import RFT41C14PhysicalMasks

public section

/- The positive physical forms for the existing FlatCut.Readout.
   The root is arbitrary here; primitivity belongs to the later rank step. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength

/-- Explicit coordinate and Fourier forms for the fourteen time labels. -/
@[expose] def literal14 (q : ℂ) : Forms := fun s =>
  match s with
  | .inl i =>
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | .inr j =>
    { toFun := fun x => ∑ k : Key, q^(j.val*k.val) * x k
      map_add' := by
        intro x y
        change (∑ k : Key, q^(j.val*k.val) * (x k + y k)) =
          (∑ k : Key, q^(j.val*k.val) * x k) +
          (∑ k : Key, q^(j.val*k.val) * y k)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        change (∑ k : Key, q^(j.val*k.val) * (c * x k)) =
          c * (∑ k : Key, q^(j.val*k.val) * x k)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _ }

end RF.T41.Fourteen.PhysicalLength
