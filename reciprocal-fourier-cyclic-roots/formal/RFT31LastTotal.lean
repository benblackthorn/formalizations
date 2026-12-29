module

public import RFT31LastColumns
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open HalfGuard

theorem total_cast (F : ℕ → ℕ) (n : ℕ) :
    (total F n : ZMod 8) = ∑ j ∈ Finset.range n, (F j : ZMod 8) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, Finset.sum_range_succ]

theorem twenty_six (F : ℕ → ℕ) :
    (total F 26 : ZMod 8) = ∑ j : Label, (F j.val : ZMod 8) := by
  rw [total_cast]
  symm
  refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.val_lt)
    (fun x _ y _ h => ZMod.val_injective 26 h) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨(j : Label), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩

theorem read_column (d p a k : ℕ) :
    (column d p a k : ZMod 8) =
      ∑ z ∈ lags, read 8 d (entry p a k z.1.val z.2.val) := by
  unfold column lags
  rw [twenty_six, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro h _
  exact twenty_six _

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
