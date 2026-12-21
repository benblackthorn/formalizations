module

/- Extracted from Inner Product against Low Probabilistic Rank, commit 18bf05d.
   See PROVENANCE.md for the changes to the shared proofs. -/

public import WalshRank

/-! # Exact multilinear majority and its matrix rank -/

public section
noncomputable section
open Classical

namespace WalshRank

/-- The rank of a constant matrix is at most one. -/
theorem rank_const_le {n : ℕ} (c : ℂ) :
    (Matrix.of (fun _ _ => c) : CM n).rank ≤ 1 := by
  have heq : (Matrix.of (fun _ _ => c) : CM n) =
      Matrix.vecMulVec (fun _ => c) (fun _ => 1) := by
    ext x y
    simp [Matrix.vecMulVec]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

/-- The rank of a sum of two matrices is at most the sum of their ranks. -/
theorem rank_add_le {n : ℕ} (A B : CM n) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a finite matrix sum is at most the sum of the ranks. -/
theorem rank_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (A : ι → CM n) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem rank_factor {A : Type} [Fintype A] (M : Matrix A A ℂ) :
    ∃ U : Matrix A (Fin M.rank) ℂ, ∃ V : Matrix (Fin M.rank) A ℂ, U * V = M := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ M.mulVecLin.range M.finrank_range_mulVecLin
  let column (j : A) : M.mulVecLin.range :=
    ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  refine ⟨Matrix.of (fun i k => (b k).val i), Matrix.of (fun k j => b.repr (column j) k), ?_⟩
  ext i j
  have h := congrArg (fun v : M.mulVecLin.range => v.val i) (b.sum_repr (column j))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, column, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply] using h

/-- The rank of a Hadamard product is at most the product of the ranks. -/
theorem rank_hadamard_le {n : ℕ} (A B : CM n) :
    (A.hadamard B).rank ≤ A.rank * B.rank := by
  obtain ⟨U, V, hA⟩ := rank_factor A
  obtain ⟨W, Z, hB⟩ := rank_factor B
  let L : Matrix (Word n) (Fin A.rank × Fin B.rank) ℂ :=
    Matrix.of fun x ij => U x ij.1 * W x ij.2
  let R : Matrix (Fin A.rank × Fin B.rank) (Word n) ℂ :=
    Matrix.of fun ij y => V ij.1 y * Z ij.2 y
  have heq : A.hadamard B = L * R := by
    ext x y
    conv_lhs => rw [← hA, ← hB]
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [L, R, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [heq]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- Entrywise products multiply the individual rank bounds. -/
theorem rank_entrywise_prod_le {n : ℕ} {ι : Type*} (s : Finset ι) (A : ι → CM n) :
    (Matrix.of (fun x y => ∏ i ∈ s, A i x y) : CM n).rank ≤ ∏ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rank_const_le (n := n) 1)
  | @insert i s hi ih =>
    have heq : (Matrix.of (fun x y => ∏ j ∈ insert i s, A j x y) : CM n) =
        (A i).hadamard (Matrix.of fun x y => ∏ j ∈ s, A j x y) := by
      ext x y
      simp [Finset.prod_insert hi]
    rw [heq, Finset.prod_insert hi]
    exact (rank_hadamard_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Multilinear majority, with the sign `+1` represented by `true`. -/
@[expose] def vote {n h : ℕ} (M : Fin h → CM n) : CM n := Matrix.of fun x y =>
  ∑ b : Fin h → Bool,
    (if 2 * (Finset.univ.filter fun i => b i = true).card > h then (1 : ℂ) else -1) *
      ∏ i, ((1 + (if b i = true then M i x y else (-M i x y))) / 2)

/-- A strict majority of correct entries determines the vote even with arbitrary other entries. -/
theorem vote_correct {n h : ℕ} (M : Fin h → CM n) (x y : Word n) (z : ℝ)
    (hz : z = 1 ∨ z = -1)
    (hgood : 2 * (Finset.univ.filter fun i => M i x y ≠ (z : ℂ)).card < h) :
    vote M x y = (z : ℂ) := by
  let weight (i : Fin h) (b : Bool) : ℂ :=
    (1 + (if b = true then M i x y else (-M i x y))) / 2
  let good := Finset.univ.filter fun i : Fin h => M i x y = (z : ℂ)
  let bad := Finset.univ.filter fun i : Fin h => M i x y ≠ (z : ℂ)
  have hpartition : good.card + bad.card = h := by
    simpa only [good, bad, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin h => M i x y = (z : ℂ)))
  change 2 * bad.card < h at hgood
  have hmajor : h < 2 * good.card := by omega
  -- At each coordinate the two possible weights sum to one.
  have hmass : (∑ b : Fin h → Bool, ∏ i, weight i (b i)) = 1 := by
    rw [← Fintype.prod_sum]
    refine (Finset.prod_congr rfl fun i _ => ?_).trans Finset.prod_const_one
    simp only [Fintype.sum_bool, weight, ite_true, Bool.false_eq_true, ite_false]
    ring
  -- A bit pattern with nonzero weight agrees with every correct input.
  have hsign (b : Fin h → Bool) (hb : (∏ i, weight i (b i)) ≠ 0) :
      (if 2 * (Finset.univ.filter fun i => b i = true).card > h then (1 : ℂ) else -1) =
        (z : ℂ) := by
    have hnonzero (i : Fin h) : weight i (b i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hb) i (Finset.mem_univ _)
    let positives := Finset.univ.filter fun i => b i = true
    change (if 2 * positives.card > h then (1 : ℂ) else -1) = (z : ℂ)
    rcases hz with hpos | hneg
    · have hsub : good ⊆ positives := by
        intro i hi
        have hi' : M i x y = (1 : ℂ) := by simpa [good, hpos] using hi
        have hbit : b i = true := by
          cases hbi : b i with
          | true => rfl
          | false =>
            exfalso
            exact hnonzero i (by simp [weight, hi', hbi])
        simp [positives, hbit]
      have hle := Finset.card_le_card hsub
      have hlt : h < 2 * positives.card := by omega
      simp [hlt, hpos]
    · have hsub : positives ⊆ bad := by
        intro i hi
        have hbit : b i = true := by simpa [positives] using hi
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hi'
        exact hnonzero i (by simp [weight, hbit, hi', hneg])
      have hle := Finset.card_le_card hsub
      have hlt : ¬h < 2 * positives.card := by omega
      simp [hlt, hneg]
  change (∑ b : Fin h → Bool,
    (if 2 * (Finset.univ.filter fun i => b i = true).card > h then (1 : ℂ) else -1) *
      ∏ i, weight i (b i)) = (z : ℂ)
  calc
    _ = (z : ℂ) * (∑ b : Fin h → Bool, ∏ i, weight i (b i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (∏ i, weight i (b i)) = 0
      · simp [hb]
      · rw [hsign b hb]
    _ = _ := by rw [hmass, mul_one]

/-- For `h` inputs of rank at most `r ≥ 1`, the vote has rank at most `(2 * r) ^ (2 * h)`. -/
theorem vote_rank {n h r : ℕ} (M : Fin h → CM n) (hr : 1 ≤ r)
    (hM : ∀ i, (M i).rank ≤ r) : (vote M).rank ≤ (2 * r) ^ (2 * h) := by
  let indicator (i : Fin h) (b : Bool) : CM n :=
    Matrix.of fun x y => (1 + (if b = true then M i x y else (-M i x y))) / 2
  have hindicator (i : Fin h) (b : Bool) : (indicator i b).rank ≤ 2 * r := by
    let c : ℂ := if b = true then 1 / 2 else -(1 / 2)
    let C : CM n := Matrix.of fun _ _ => c
    let K : CM n := Matrix.of fun _ _ => (1 : ℂ) / 2
    have heq : indicator i b = K + C.hadamard (M i) := by
      ext x y
      cases b <;> simp [indicator, K, C, c] <;> ring
    rw [heq]
    calc
      _ ≤ K.rank + (C.hadamard (M i)).rank := rank_add_le _ _
      _ ≤ 1 + (1 * r) := Nat.add_le_add (rank_const_le _)
        ((rank_hadamard_le _ _).trans (Nat.mul_le_mul (rank_const_le _) (hM i)))
      _ ≤ 2 * r := by omega
  let pattern (b : Fin h → Bool) : CM n := Matrix.of fun x y => ∏ i, indicator i (b i) x y
  let term (b : Fin h → Bool) : CM n :=
    (Matrix.of fun _ _ =>
      if 2 * (Finset.univ.filter fun i => b i = true).card > h then (1 : ℂ) else -1).hadamard
        (pattern b)
  have hvote : vote M = ∑ b, term b := by
    ext x y
    simp only [vote, indicator, pattern, term, Matrix.of_apply, Matrix.sum_apply,
      Matrix.hadamard_apply]
  have hpattern (b : Fin h → Bool) : (pattern b).rank ≤ (2 * r) ^ h := by
    calc
      _ ≤ ∏ i, (indicator i (b i)).rank := rank_entrywise_prod_le _ _
      _ ≤ ∏ _i : Fin h, 2 * r := Finset.prod_le_prod fun i _ => hindicator i (b i)
      _ = (2 * r) ^ h := by simp
  have hterm (b : Fin h → Bool) : (term b).rank ≤ (2 * r) ^ h := by
    exact (rank_hadamard_le _ _).trans
      (by simpa using Nat.mul_le_mul (rank_const_le _) (hpattern b))
  rw [hvote]
  calc
    _ ≤ ∑ b : Fin h → Bool, (term b).rank := rank_sum_le _ _
    _ ≤ ∑ _b : Fin h → Bool, (2 * r) ^ h := Finset.sum_le_sum fun b _ => hterm b
    _ = 2 ^ h * (2 * r) ^ h := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_bool]
    _ ≤ (2 * r) ^ (2 * h) := by
      rw [two_mul h, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end WalshRank
