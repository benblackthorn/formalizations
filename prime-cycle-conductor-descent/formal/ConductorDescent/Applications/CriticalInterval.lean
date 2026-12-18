module

public import ConductorDescent.Applications.CriticalSums
import Mathlib.Algebra.Field.ZMod

/-!
# An interval containing a critical sumset

Start at the possibly exceptional site. In a coordinate taking
one step to one, any occupied positive position has an occupied
predecessor. All smaller nonnegative positions are occupied.
-/

public section

namespace ConductorDescent.Davenport

open Finset
open scoped Pointwise

variable {p : ℕ} {S T : Finset (ZMod p)}

private theorem exceptional (h : HasStep S) :
    ∃ t u : ZMod p, t ≠ 0 ∧ ∀ x ∈ S, x ≠ u → x - t ∈ S := by
  obtain ⟨t, hn, hl⟩ := h
  have hi := card_sdiff_add_card_inter S (S + {t})
  have hc : #(S \ (S + {t})) ≤ 1 := by omega
  by_cases hd : (S \ (S + {t})).Nonempty
  · obtain ⟨u, hu⟩ := hd
    refine ⟨t, u, hn, fun x hx hxu => ?_⟩
    by_contra he
    apply hxu
    exact card_le_one.mp hc x (mem_sdiff.mpr ⟨hx, mt mem_shift.mp he⟩) u hu
  refine ⟨t, 0, hn, fun x hx _ => ?_⟩
  by_contra he
  exact hd ⟨_, mem_sdiff.mpr ⟨hx, mt mem_shift.mp he⟩⟩

private theorem initial [NeZero p] {v : ZMod p} (hv : v ∈ S)
    (hs : ∀ y ∈ S, y ≠ 0 → y - 1 ∈ S) : v.val < #S := by
  have h (m k : ℕ) (hm : m ≤ k) (hl : k < p) (hk : (k : ZMod p) ∈ S) :
      (m : ZMod p) ∈ S := by
    induction k, hm using Nat.le_induction with
    | base => exact hk
    | succ i _ ih =>
      have hi : (i.succ : ZMod p) ≠ 0 := by
        rw [ne_eq, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt hl]
        omega
      exact ih (by omega) (by simpa using hs _ hk hi)
  have hcard : #(range (v.val + 1)) ≤ #S := by
    apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p))
    · intro i hi
      exact h i v.val (Nat.le_of_lt_succ (mem_range.mp hi)) v.val_lt (by simpa)
    intro i hi j hj he
    have hv := v.val_lt
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hv' := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega : i < p),
      ZMod.val_natCast_of_lt (by omega : j < p)] at hv'
  rwa [card_range] at hcard

/-- The critical sum fills an affine interval of its own cardinality. -/
theorem critical_interval [NeZero p] (hp : p.Prime)
    (hs : 2 ≤ #S) (ht : 2 ≤ #T) (hm : #(S + T) = #S + #T - 1) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x ∈ S + T, (a * x + b).val < #(S + T) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hc : #(S + T) < p
  · obtain ⟨t, u, hn, h⟩ := exceptional (critical_step hp hs ht hm hc)
    let f (x : ZMod p) := t⁻¹ * x + -(t⁻¹ * u)
    refine ⟨t⁻¹, -(t⁻¹ * u), inv_ne_zero hn, fun x hx => ?_⟩
    have hi : f x ∈ (S + T).image f := mem_image_of_mem f hx
    refine lt_of_lt_of_le (initial hi ?_) card_image_le
    intro y hy hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hz' : z ≠ u := by
      rintro rfl
      exact hy' (add_neg_cancel _)
    exact mem_image.mpr ⟨z - t, h z hz hz', by
      simp only [f, mul_sub, inv_mul_cancel₀ hn]
      exact sub_add_eq_add_sub _ _ _⟩
  exact ⟨1, 0, one_ne_zero, fun _ _ => lt_of_lt_of_le (ZMod.val_lt _) (le_of_not_gt hc)⟩

end ConductorDescent.Davenport
