module

public import WalshRank

import WGEvaluate
import WGIsolation
import WProductLaw

/-! # Probabilistic rank of one OR gate -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

/-- Independent child samples and a random subset list give the one-gate rank bound. -/
theorem gate_simulation : OneGate := by
  intro n m L b g hL hm hg hchild
  obtain ⟨Ω₀, inst₀, p₀, s, hp₀, hsum₀, hiso⟩ := isolation m L hL hm
  unfold PRank at hchild
  choose Ω inst p M hp hsum hrank herr using hchild
  -- The coordinate `none` samples the subset list, and `some i` samples child `i`.
  let Ω' : Option (Fin m) → Type := fun i => i.elim Ω₀ Ω
  let inst' (i : Option (Fin m)) : Fintype (Ω' i) :=
    match i with
    | none => inst₀
    | some j => inst j
  let p' (i : Option (Fin m)) : Ω' i → ℝ :=
    match i with
    | none => p₀
    | some j => p j
  have hnonneg (i : Option (Fin m)) (a : Ω' i) : 0 ≤ p' i a := by
    cases i with
    | none => exact hp₀ a
    | some j => exact hp j a
  have hmass (i : Option (Fin m)) : (∑ a, p' i a) = 1 := by
    cases i with
    | none => exact hsum₀
    | some j => exact hsum j
  let weight (ω : ∀ i, Ω' i) : ℝ := ∏ i, p' i (ω i)
  let sample (ω : ∀ i, Ω' i) : CM n :=
    evaluate (s (ω none)) (fun i => M i (ω (some i)))
  have hw (ω : ∀ i, Ω' i) : 0 ≤ weight ω :=
    Finset.prod_nonneg fun i _ => hnonneg i (ω i)
  have heval (ω : ∀ i, Ω' i) :=
    evaluate_gate n m L b (s (ω none)) (fun i => M i (ω (some i))) hL hm (fun i => hrank i _)
  refine ⟨_, inferInstance, weight, sample, hw, ?_, fun ω => (heval ω).1, ?_⟩
  · change (∑ ω : (∀ i, Ω' i), ∏ i, p' i (ω i)) = 1
    rw [← Fintype.prod_sum]
    simp [hmass]
  intro x y
  let A := Finset.univ.filter fun i => g i x y = -1
  let good (i : Option (Fin m)) : Ω' i → Prop :=
    match i with
    | none => fun a => A.Nonempty → hit (s a) A
    | some j => fun a => M j a x y = (g j x y : ℂ)
  have hbound (i : Option (Fin m)) :
      (∑ a, if good i a then 0 else p' i a) ≤
        i.elim (1 / 8) (fun _ => ((2 : ℝ) ^ (L+4))⁻¹) := by
    cases i with
    | none =>
      by_cases hA : A.Nonempty
      · calc
          _ = ∑ a : Ω₀, if hit (s a) A then 0 else p₀ a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hhit : hit (s a) A <;> simp [good, p', hA, hhit]
          _ ≤ _ := hiso A hA
      · simp [good, hA]
    | some j => exact herr j x y
  have hbudget : (m : ℝ) * ((2 : ℝ) ^ (L+4))⁻¹ ≤ 1 / 16 := by
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hm
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num) _), pow_add, mul_left_comm]
    norm_num
    exact hm'
  calc
    _ ≤ ∑ ω, ∑ i, if good i (ω i) then 0 else weight ω := by
      refine Finset.sum_le_sum fun ω _ => ?_
      have hterm (i : Option (Fin m)) : 0 ≤ (if good i (ω i) then 0 else weight ω) := by
        split
        · exact le_rfl
        · exact hw ω
      by_cases h : sample ω x y = (gate g x y : ℂ)
      · rw [ite_eq_left h]
        exact Finset.sum_nonneg fun i _ => hterm i
      · rw [ite_eq_right h]
        have hn : ¬∀ i, good i (ω i) := fun hgood =>
          h ((heval ω).2 g x y hg (fun i => hgood (some i)) (hgood none))
        obtain ⟨i, hi⟩ := not_forall.mp hn
        simpa only [ite_eq_right hi] using
          (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i))
    _ = ∑ i, ∑ a, if good i a then 0 else p' i a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => product_rejection p' hmass i (good i)
    _ ≤ ∑ i : Option (Fin m), i.elim (1 / 8) (fun _ => ((2 : ℝ) ^ (L+4))⁻¹) :=
      Finset.sum_le_sum fun i _ => hbound i
    _ = 1 / 8 + (m : ℝ) * ((2 : ℝ) ^ (L+4))⁻¹ := by
      simp [univ_option, nsmul_eq_mul]
    _ ≤ 1 / 8 + 1 / 16 := add_le_add_right hbudget _
    _ ≤ 1 / 3 := by norm_num

end WalshRank.Gates
