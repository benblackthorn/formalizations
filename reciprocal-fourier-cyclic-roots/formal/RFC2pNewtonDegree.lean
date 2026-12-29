module

public import RFC2pNewtonBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators

/-- At p=2t+1 this is exactly (p²+3)/4. -/
@[expose] def precision (t : ℕ) : ℕ := t * (t+1) + 1

private theorem two_losses (t : ℕ) :
    (∑ i ∈ Finset.range t, (t - i)) + (∑ i ∈ Finset.range t, (t - i)) = t*(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : (∑ i ∈ Finset.range (t+1), (t + 1 - i)) =
        (∑ i ∈ Finset.range t, (t - i)) + (t+1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [h]
    calc
      _ = (∑ i ∈ Finset.range t, (t - i)) + (∑ i ∈ Finset.range t, (t - i)) + 2*(t+1) := by ring
      _ = _ := by rw [ih]; ring

private theorem loss_block (a t : ℕ) :
    (∑ i : Fin a, (t - i.val)) ≤ ∑ i ∈ Finset.range t, (t - i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => t-i) a]
  rcases le_total a t with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun _ _ _ => Nat.zero_le _)
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun e => hi (Finset.mem_range.mpr e))

/-- Each node index k has charge max(0,t−k). There are at most
two indices of each value, regardless of the sizes of the two blocks. -/
theorem degree_loss (a b t : ℕ) :
    (∑ i : Fin a ⊕ Fin b, (t - degree i)) ≤ t*(t+1) := by
  rw [Fintype.sum_sum_type, ← two_losses t]
  exact Nat.add_le_add (loss_block a t) (loss_block b t)

/-- Uniform precision including both empty blocks, arbitrary rectangular
minors and d greater than the prime. No sorting of the selected rows. -/
theorem degree_bound {a b d : ℕ} (t : ℕ) (g : Fin d → Fin a ⊕ Fin b)
    (hg : Function.Injective g) :
    d*t + 1 ≤ (∑ i, degree (g i)) + precision t := by
  have hc : (∑ i, (t - degree (g i))) ≤ t*(t+1) := by
    calc
      _ = ∑ k ∈ Finset.univ.image g, (t - degree k) := (Finset.sum_image hg.injOn).symm
      _ ≤ ∑ k : Fin a ⊕ Fin b, (t - degree k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := degree_loss a b t
  have h : d*t ≤ (∑ i, degree (g i)) + (∑ i, (t - degree (g i))) := by
    calc
      _ = ∑ _i : Fin d, t := by simp
      _ ≤ ∑ i, (degree (g i) + (t - degree (g i))) :=
        Finset.sum_le_sum fun i _ => by omega
      _ = _ := Finset.sum_add_distrib
  unfold precision
  omega

end Legendre.Kary.Signed.C2pNewton
