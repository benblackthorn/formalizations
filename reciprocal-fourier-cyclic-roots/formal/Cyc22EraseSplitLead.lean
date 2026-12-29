module

public import Cyc22EraseSplitFifth

public section

/- First discrepant moment without a power-series interface.
   A degree-k affine pullback has only one surviving leading
   contribution when the lower moments coincide. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

/-- Linearity of the price functional on residue-valued functions. -/
@[expose] def LinearPrice (L : (F → F) → F) : Prop :=
  ∀ (a b : F) (f g : F → F),
    L (fun t => a * f t + b * g t) = a * L f + b * L g

/-- Value of the functional on the monomial of degree k. -/
@[expose] def delta (L : (F → F) → F) (k : ℕ) : F := L (fun t => t^k)
/-- Vanishing of all monomial values below degree k. -/
@[expose] def Lower (L : (F → F) → F) (k : ℕ) : Prop := ∀ i : ℕ, i < k → delta L i = 0

variable {L : (F → F) → F}

private theorem shifted (linL : LinearPrice L) (a b : F) (k e : ℕ)
    (h : Lower L (e+k)) :
    L (fun t => t^e * (a*t+b)^k) = a^k * delta L (e+k) := by
  induction k generalizing e with
  | zero => simp [delta]
  | succ k ih =>
    have count : e+1+k = e+k.succ := Nat.add_right_comm e 1 k
    have low : Lower L (e+k) := by
      intro i hi
      exact h i (Nat.lt_succ_of_lt hi)
    have high : Lower L (e+1+k) := by rwa [count]
    calc
      _ = L (fun t => a * (t^(e+1)*(a*t+b)^k) + b * (t^e*(a*t+b)^k)) := by
        apply congrArg L
        funext t
        rw [pow_succ,pow_succ t e]
        ring
      _ = _ := by
        rw [linL a b (fun t => t^(e+1)*(a*t+b)^k) (fun t => t^e*(a*t+b)^k),
          ih _ high,ih _ low,h (e+k) (Nat.lt_succ_self _),count,pow_succ]
        ring

theorem leading (linL : LinearPrice L) (a b : F) (k : ℕ) (h : Lower L k) :
    L (fun t => (a*t+b)^k) = a^k * delta L k := by
  simpa using shifted linL a b k 0 (by simpa using h)

theorem first_loss {S Y : Finset F} (s₃ : S.card = 3) (y₃ : Y.card = 3)
    (d₀ : delta L 0 = 0) (d₁ : delta L 1 = 0)
    (rectangle : ∀ k : ℕ, 2 ≤ k → k ≤ 5 → Lower L k →
      ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y, delta L k * rect k s t y z = 0) :
    ∀ k : ℕ, k ≤ 5 → delta L k = 0 := by
  have through (n : ℕ) (hn : n ≤ 6) : Lower L n := by
    induction n with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ n ih =>
      have prev := ih (Nat.le_trans (Nat.le_succ n) hn)
      intro i hi
      by_cases early : i < n
      · exact prev i early
      have last : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt early)
      subst i
      by_cases low : 2 ≤ n
      · exact force s₃ y₃ low (Nat.le_of_succ_le_succ hn) _
          (rectangle n low (Nat.le_of_succ_le_succ hn) prev)
      have cases_n : n = 0 ∨ n = 1 := by
        exact (show ∀ t : Fin 2, t.val = 0 ∨ t.val = 1 by decide)
          ⟨n,Nat.lt_of_not_le low⟩
      rcases cases_n with rfl | rfl
      · exact d₀
      · exact d₁
  intro k hk
  exact through 6 (by decide) k (Nat.lt_succ_of_le hk)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
