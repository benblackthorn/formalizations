module

public import Cyc22EraseSplitLead

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- The minority bit has four exclusive keys. A shift places the
   shared key at 0 and the unique missing key at m. The reference
   law supported at {0,m} is additively separated in s and y. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

/-- Sum of sampled values corrected by weighted values at m and zero. -/
@[expose] def Window (N : Finset F) (a : F → F) (m c : F) (f : F → F) : F :=
  (∑ j ∈ N, f (a j)) - (c * f m + (4-c) * f 0)

/-- Power sum of shifted and scaled samples over the negative set. -/
@[expose] def side (N : Finset F) (a : F → F) (m : F) (k : ℕ) (s y : F) : F :=
  ∑ j ∈ N, ((s-y)*a j + -(m*s))^k

theorem window_linear (N : Finset F) (a : F → F) (m c : F) :
    LinearPrice (Window N a m c) := by
  intro u v f g
  unfold Window
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

private theorem decompose (N : Finset F) (a : F → F) (m c : F)
    (k : ℕ) (low : Lower (Window N a m c) k) (s y : F) :
    side N a m k s y =
      delta (Window N a m c) k * (s-y)^k + c * (-(m*y))^k + (4-c) * (-(m*s))^k := by
  have e := leading (window_linear N a m c) (s-y) (-(m*s)) k low
  have eg : (s-y)*m + -(m*s) = -(m*y) := by ring
  have e₀ : (s-y)*0 + -(m*s) = -(m*s) := by ring
  change side N a m k s y - (c * ((s-y)*m + -(m*s))^k +
    (4-c) * ((s-y)*0 + -(m*s))^k) = _ at e
  rw [eg,e₀] at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

theorem shared_contradiction {S Y N : Finset F}
    (s₃ : S.card = 3) (y₃ : Y.card = 3) (n₄ : N.card = 4)
    {a : F → F} (inj : Function.Injective a)
    {m : F} (nz : m ≠ 0) (away : ∀ j ∈ N, a j ≠ 0 ∧ a j ≠ m)
    (cut : ∀ k : ℕ, 2 ≤ k → k ≤ 5 → ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y,
      side N a m k s y - side N a m k s z - side N a m k t y + side N a m k t z = 0) :
    False := by
  let c := mu N a 1 / m
  let L := Window N a m c
  have d₀ : delta L 0 = 0 := by
    simp [delta,L,Window,n₄]
  have d₁ : delta L 1 = 0 := by
    have e : c * m = mu N a 1 := div_mul_cancel₀ _ nz
    change mu N a 1 - (c * m^1 + (4-c) * 0^1) = 0
    rw [pow_one,pow_one,mul_zero,add_zero,e,sub_self]
  have agree : ∀ k : ℕ, k ≤ 5 → delta L k = 0 := by
    refine first_loss s₃ y₃ d₀ d₁ ?_
    intro k lo hi low s hs t ht y hy z hz
    have d := decompose N a m c k low
    calc
      _ = side N a m k s y - side N a m k s z - side N a m k t y + side N a m k t z := by
        rw [d,d,d,d]
        unfold rect L
        ring
      _ = 0 := cut k lo hi s hs t ht y hy z hz
  have value (k : ℕ) (hk : k < 5) : mu N a (k+1) = c*m^(k+1) := by
    have e := agree (k+1) (by exact hk)
    change mu N a (k+1) - (c * m^(k+1) + (4-c) * 0^(k+1)) = 0 at e
    rw [zero_pow (Nat.succ_ne_zero k),mul_zero,add_zero] at e
    exact sub_eq_zero.mp e
  apply four N inj n₄ m away
  intro k hk
  rw [value (k+1) (Nat.succ_lt_succ hk),value k (Nat.lt_trans hk (by decide)),pow_succ m (k+1)]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
