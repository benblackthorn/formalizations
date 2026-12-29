module

public import Cyc22EraseSplitWeight

public section

/- Two-by-two minors vanish only if the first five moments of
   the five distinct shorter keys match a single repeated node.
   Use the distinct-node cancellation, not a root count. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

theorem disjoint_contradiction {S Y N : Finset F}
    (s₃ : S.card = 3) (y₃ : Y.card = 3) (n₅ : N.card = 5)
    (cut : ∀ k : ℕ, 2 ≤ k → k ≤ 5 → ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y,
      productMoment N k (s-y) (t-z) = productMoment N k (s-z) (t-y)) :
    False := by
  let u := price N (fun j => j)
  have d₀ : delta (deviation N u) 0 = 0 := by
    simp [delta,deviation,price_constant n₅]
  have d₁ : delta (deviation N u) 1 = 0 := by
    simp [delta,deviation,u]
  have agree : ∀ k : ℕ, k ≤ 5 → delta (deviation N u) k = 0 := by
    refine first_loss s₃ y₃ d₀ d₁ ?_
    intro k lo hi low s hs t ht y hy z hz
    calc
      _ = productMoment N k (s-y) (t-z) - productMoment N k (s-z) (t-y) := by
        rw [product_expand n₅ low,product_expand n₅ low]
        unfold rect
        ring
      _ = 0 := sub_eq_zero.mpr (cut k lo hi s hs t ht y hy z hz)
  have value (k : ℕ) (hk : k ≤ 5) : mu N id k = 5*u^k := by
    by_cases h0 : k = 0
    · subst k
      simp [mu,n₅]
    have e : price N (fun j => j^k) = u^k := sub_eq_zero.mp (agree k hk)
    rw [price_parts,pow_sum k (Nat.pos_of_ne_zero h0) hk] at e
    change 0 - 2 * mu N id k = u^k at e
    rw [← e]
    have eleven : (-10:F) = 1 := by decide
    calc
      mu N id k = (-10:F) * mu N id k := by rw [eleven,one_mul]
      _ = _ := by ring
  refine five N (a := id) (fun _ _ e => e) n₅ u ?_
  intro k hk
  rw [value (k+1) (by exact hk),value k (by exact hk.le),pow_succ]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
