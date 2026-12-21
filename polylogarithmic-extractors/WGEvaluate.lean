module

public import WalshRank

import WVote

/-! # Deterministic evaluation of the OR polynomial -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

private theorem evaluate_rank_le {n m L b : ℕ}
    (s : Fin (32 * L) → Finset (Fin m)) (M : Fin m → CM n)
    (hM : ∀ i, (M i).rank ≤ 2 ^ b) :
    (evaluate s M).rank ≤ 1 + (1 + m * (1 + 2 ^ b)) ^ (32 * L) := by
  let constant (c : ℂ) : CM n := Matrix.of fun _ _ => c
  -- Each term is the negative of the mark used in the polynomial.
  let term (i : Fin m) : CM n := constant (-(1 / 2)) + (constant (1 / 2)).hadamard (M i)
  let factor (j : Fin (32 * L)) : CM n := constant 1 + ∑ i ∈ s j, term i
  let product : CM n := Matrix.of fun x y => ∏ j, factor j x y
  have hterm (i : Fin m) : (term i).rank ≤ 1 + 2 ^ b := calc
    _ ≤ (constant (-(1 / 2))).rank + ((constant (1 / 2)).hadamard (M i)).rank :=
      rank_add_le _ _
    _ ≤ 1 + (1 * 2 ^ b) := Nat.add_le_add (rank_const_le _)
      ((rank_hadamard_le _ _).trans (Nat.mul_le_mul (rank_const_le _) (hM i)))
    _ = _ := by rw [one_mul]
  have hfactor (j : Fin (32 * L)) : (factor j).rank ≤ 1 + m * (1 + 2 ^ b) := by
    have hcard : (s j).card ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ (s j))
    calc
      _ ≤ (constant 1).rank + (∑ i ∈ s j, term i).rank := rank_add_le _ _
      _ ≤ 1 + ∑ i ∈ s j, (1 + 2 ^ b) :=
        Nat.add_le_add (rank_const_le _) ((rank_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => hterm i))
      _ = 1 + (s j).card * (1 + 2 ^ b) := by simp
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _
  have hproduct : product.rank ≤ (1 + m * (1 + 2 ^ b)) ^ (32 * L) := calc
    _ ≤ ∏ j, (factor j).rank := rank_entrywise_prod_le _ _
    _ ≤ ∏ _j : Fin (32 * L), (1 + m * (1 + 2 ^ b)) :=
      Finset.prod_le_prod fun j _ => hfactor j
    _ = _ := by simp
  have hfactor_apply (j : Fin (32 * L)) (x y : Word n) :
      factor j x y = 1 - ∑ i ∈ s j, (1 - M i x y) / 2 := by
    simp only [factor, term, constant, Matrix.add_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.hadamard_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg (fun z : ℂ => 1 + z) (Finset.sum_congr rfl fun i _ => ?_)
    ring
  have hevaluate : evaluate s M = constant (-1) + (constant 2).hadamard product := by
    ext x y
    simp only [evaluate, constant, product, Matrix.add_apply, Matrix.of_apply,
      Matrix.hadamard_apply, hfactor_apply]
    ring
  rw [hevaluate]
  calc
    _ ≤ (constant (-1)).rank + ((constant 2).hadamard product).rank := rank_add_le _ _
    _ ≤ 1 + 1 * (1 + m * (1 + 2 ^ b)) ^ (32 * L) := Nat.add_le_add (rank_const_le _)
      ((rank_hadamard_le _ _).trans (Nat.mul_le_mul (rank_const_le _) hproduct))
    _ = _ := by rw [one_mul]

private theorem gate_rank_bound {m L b : ℕ} (hL : 1 ≤ L) (hm : m ≤ 2 ^ L) :
    1 + (1 + m * (1 + 2 ^ b)) ^ (32 * L) ≤ 2 ^ (128 * L * (L + b + 1)) := by
  let k := L + b + 1
  let e := 32 * L * (2 * k)
  have htwo : (1 : ℕ) ≤ 2 := by decide
  have hone_add_pow (a : ℕ) : 1 + (2 : ℕ) ^ a ≤ 2 ^ (a + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right (one_le_pow₀ htwo) _
  have hbase : 1 + m * (1 + 2 ^ b) ≤ (2 : ℕ) ^ (2 * k) := calc
    _ ≤ 1 + 2 ^ L * 2 ^ (b + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul hm (hone_add_pow b)) _
    _ = 1 + 2 ^ k := by simp only [← pow_add, k, Nat.add_assoc]
    _ ≤ 2 ^ (k + 1) := hone_add_pow k
    _ ≤ _ := pow_le_pow_right₀ htwo (by dsimp [k]; omega)
  have he : 1 ≤ e :=
    Nat.mul_pos (Nat.mul_pos (by decide) hL) (Nat.mul_pos (by decide) (by dsimp [k]; omega))
  calc
    _ ≤ 1 + (2 ^ (2 * k)) ^ (32 * L) :=
      Nat.add_le_add_left (Nat.pow_le_pow_left hbase _) _
    _ = 1 + 2 ^ e := by rw [← pow_mul, Nat.mul_comm (2 * k) (32 * L)]
    _ ≤ 2 ^ (e + 1) := hone_add_pow e
    _ ≤ 2 ^ (e + e) := pow_le_pow_right₀ htwo (Nat.add_le_add_left he e)
    _ = _ := by congr 1; dsimp [e, k]; ring

/-- The OR polynomial has bounded rank. At an entry where all sampled child matrices
are correct, it gives the right sign if there are no marks or a subset isolates a mark. -/
theorem evaluate_gate : EvaluateGate := by
  intro n m L b s M hL hm hM
  refine ⟨(evaluate_rank_le s M hM).trans (gate_rank_bound hL hm), ?_⟩
  intro g x y hg hmatch hisolate
  let A : Finset (Fin m) := Finset.univ.filter fun i => g i x y = -1
  change A.Nonempty → hit s A at hisolate
  have hmem (i : Fin m) : i ∈ A ↔ g i x y = -1 := by simp [A]
  have hmark (i : Fin m) : (1 - M i x y) / 2 = if i ∈ A then (1 : ℂ) else 0 := by
    rcases hg i x y with hpos | hneg
    · have hi : i ∉ A := by rw [hmem, hpos]; norm_num
      simp [hmatch i, hpos, hi]
    · have hi : i ∈ A := (hmem i).mpr hneg
      norm_num [hmatch i, hneg, hi]
  have hsum (j : Fin (32 * L)) :
      ∑ i ∈ s j, (1 - M i x y) / 2 = (((s j) ∩ A).card : ℂ) := calc
    _ = ∑ i ∈ s j, if i ∈ A then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun i _ => hmark i
    _ = ∑ _i ∈ s j ∩ A, (1 : ℂ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    _ = _ := by simp
  have hgate : (∃ i, g i x y = -1) ↔ A.Nonempty := by
    simp only [Finset.Nonempty, hmem]
  let factor (j : Fin (32 * L)) : ℂ := 1 - ∑ i ∈ s j, (1 - M i x y) / 2
  change 2 * (∏ j, factor j) - 1 = _
  by_cases hA : A.Nonempty
  · obtain ⟨j, hj⟩ := hisolate hA
    have hzero : (∏ j, factor j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor, hsum, hj])
    simp [gate, phase, hgate, hA, hzero]
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hone : (∏ j, factor j) = 1 := calc
      _ = ∏ _j : Fin (32 * L), (1 : ℂ) :=
        Finset.prod_congr rfl fun j _ => by simp [factor, hsum, hempty]
      _ = 1 := Finset.prod_const_one
    norm_num [gate, phase, hgate, hA, hone]

end WalshRank.Gates
