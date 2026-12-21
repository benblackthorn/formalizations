module

public import WalshRank
import WBoost
import WGOne
import WGHash


/-! # The rank bound by formula depth -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

private theorem prank_mono {n r s : ℕ} {f : Table n} {ε δ : ℝ}
    (h : PRank f r ε) (hr : r ≤ s) (he : ε ≤ δ) : PRank f s δ := by
  obtain ⟨Ω, hΩ, p, M, hp, hmass, hrank, herr⟩ := h
  exact ⟨Ω, hΩ, p, M, hp, hmass, fun ω => (hrank ω).trans hr,
    fun x y => (herr x y).trans he⟩

private theorem prank_neg {n r : ℕ} {f : Table n} {ε : ℝ}
    (h : PRank f r ε) : PRank (-f) r ε := by
  obtain ⟨Ω, hΩ, p, M, hp, hmass, hrank, herr⟩ := h
  refine ⟨Ω, hΩ, p, fun ω => -M ω, hp, hmass, ?_, ?_⟩
  · intro ω
    have hr : ((-1 : ℂ) • M ω).rank = (M ω).rank :=
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))
    simpa only [neg_one_smul] using hr.le.trans (hrank ω)
  · intro x y
    simpa only [Matrix.neg_apply, Pi.neg_apply, Complex.ofReal_neg, neg_inj] using herr x y

private theorem sign_neg {n : ℕ} {f : Table n} (hf : IsSign f) : IsSign (-f) := by
  intro x y
  rcases hf x y with hx | hx <;> simp [Pi.neg_apply, hx]

private theorem sign_gate {n m : ℕ} (g : Fin m → Table n) : IsSign (gate g) := by
  intro x y
  by_cases h : ∃ i, g i x y = -1 <;> simp [gate, phase, h]

private def levelBudget (d L T : ℕ) : ℕ :=
  1000000 ^ d * L ^ (2 * d - 1) * (L + T)

private theorem leaf_error_le (L : ℕ) : ((2 : ℝ) ^ (L + 4))⁻¹ ≤ 1 / 3 := by
  rw [one_div, inv_le_inv₀ (pow_pos (by norm_num) _) (by norm_num)]
  calc
    (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ (L + 4) := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem leaf_budget_le {d L T : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    L + 2 * T + 6 ≤ levelBudget d L T := by
  have hK : 1000000 ≤ (1000000 : ℕ) ^ d := le_self_pow₀ (by decide) (by omega)
  have hLp : 1 ≤ L ^ (2 * d - 1) := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 8 * (L + T) := by omega
    _ ≤ (1000000 * 1) * (L + T) := by
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ levelBudget d L T := Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hLp)

private theorem first_gate_budget {L T : ℕ} (hL : 1 ≤ L) :
    128 * L * (L + (L + 2 * T + 6) + 1) ≤ levelBudget 1 L T := by
  calc
    _ ≤ 128 * L * (9 * (L + T)) := Nat.mul_le_mul_left _ (by omega)
    _ = 1152 * L * (L + T) := by ring
    _ ≤ 1000000 * L * (L + T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = levelBudget 1 L T := by simp [levelBudget]

private theorem amplified_rank_le {L a : ℕ} (hL : 1 ≤ L) (ha : 1 ≤ a) :
    (2 * 2 ^ a) ^ (32 * (L + 4)) ≤ 2 ^ (320 * L * a) := by
  rw [← pow_succ', ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    (a + 1) * (32 * (L + 4)) ≤ (2 * a) * (160 * L) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

private theorem next_gate_budget {d L T : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (ha : 1 ≤ levelBudget d L T) :
    128 * L * (L + 320 * L * levelBudget d L T + 1) ≤ levelBudget (d + 1) L T := by
  let a := levelBudget d L T
  have hsum : L + 320 * L * a + 1 ≤ 322 * L * a := calc
    _ = 320 * L * a + (L + 1) := by ring
    _ ≤ 320 * L * a + (2 * L) * a := by
      apply Nat.add_le_add_left
      calc
        L + 1 ≤ 2 * L * 1 := by omega
        _ ≤ (2 * L) * a := Nat.mul_le_mul_left _ ha
    _ = _ := by ring
  calc
    _ ≤ 128 * L * (322 * L * a) := Nat.mul_le_mul_left _ hsum
    _ = 41216 * L ^ 2 * a := by ring
    _ ≤ 1000000 * L ^ 2 * a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = levelBudget (d + 1) L T := by
      have hExp : 2 * (d + 1) - 1 = (2 * d - 1) + 2 := by omega
      dsimp only [a, levelBudget]
      rw [hExp, pow_succ' 1000000 d, pow_add]
      ring

private theorem rank_at_depth (am : Amplify) (og : OneGate) (hl : HashLeaf)
    {n S t L T d : ℕ} {f : Table n} (hL : 1 ≤ L) (hS : S ≤ 2 ^ L) (ht : t ≤ 2 ^ T)
    (h : Computes S t d f) :
    IsSign f ∧ PRank f (2 ^ (if d = 0 then L + 2 * T + 6 else levelBudget d L T))
      (if d = 0 then ((2 : ℝ) ^ (L + 4))⁻¹ else 1 / 3) := by
  induction h with
  | @input d f hf =>
      refine ⟨hf.1, ?_⟩
      have hleaf := hl n L T t f hL ht hf
      cases d with
      | zero => simpa using hleaf
      | succ d =>
          simpa only [Nat.succ_ne_zero, ite_false] using
            prank_mono hleaf (Nat.pow_le_pow_right (by decide) (leaf_budget_le (by omega) hL))
              (leaf_error_le L)
  | neg _ ih => exact ⟨sign_neg ih.1, prank_neg ih.2⟩
  | @join m d g hm _ ih =>
      refine ⟨sign_gate g, ?_⟩
      simp only [Nat.add_one_ne_zero, ite_false]
      have hs i := (ih i).1
      cases d with
      | zero =>
          -- Depth-zero children already have the error required by the gate.
          have hchild (i : Fin m) : PRank (g i) (2 ^ (L + 2 * T + 6))
              ((2 : ℝ) ^ (L + 4))⁻¹ := by simpa using (ih i).2
          exact prank_mono (og n m L _ g hL (hm.trans hS) hs hchild)
            (Nat.pow_le_pow_right (by decide) (first_gate_budget hL)) le_rfl
      | succ d =>
          -- Amplify each child from error 1/3 to the gate's required error.
          let a := levelBudget (d + 1) L T
          have ha : 1 ≤ a := (show 1 ≤ L + 2 * T + 6 by omega).trans
            (leaf_budget_le (by omega) hL)
          have hchild (i : Fin m) : PRank (g i) (2 ^ (320 * L * a))
              ((2 : ℝ) ^ (L + 4))⁻¹ := by
            have hi : PRank (g i) (2 ^ a) (1 / 3) := by
              simpa only [Nat.succ_ne_zero, ite_false] using (ih i).2
            exact prank_mono (am n (2 ^ a) (L + 4) (g i)
              (Nat.one_le_pow _ _ (by decide)) (by omega) (hs i) hi)
              (amplified_rank_le hL ha) le_rfl
          exact prank_mono (og n m L _ g hL (hm.trans hS) hs hchild)
            (Nat.pow_le_pow_right (by decide) (next_gate_budget (by omega) hL ha)) le_rfl

/-- The probabilistic rank bound follows from amplification and the gate and leaf estimates. -/
theorem formula_rank : RankBound := by
  intro d hd
  refine ⟨1000000 ^ d, Nat.one_le_pow _ _ (by decide), ?_⟩
  intro n S t L T f hL hS ht h
  have hd₀ : d ≠ 0 := by omega
  simpa only [hd₀, ite_false, levelBudget] using
    rank_at_depth amplify gate_simulation hash_leaf hL hS ht h

end WalshRank.Gates
