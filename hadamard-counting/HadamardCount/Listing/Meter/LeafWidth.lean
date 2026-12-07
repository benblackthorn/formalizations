/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.LeafInstructions
public import HadamardCount.Listing.Meter.WordFit

/-!
# Values of the leaf check fit a word

The leaf width `W = leafWordBits m n b bc` is `16(m + n + b + bc + 10) + 8`.
The theorem `leafLimit_fits` shows that `leafLimit m n b bc < 2^(W-1)`.
For `all_leaf_words`, the pivot rank satisfies `P.r ≤ n`, and each entry of the pivot
matrix `Q` has absolute value at most `E`. The bound `2^b` covers `E` and the absolute
values of the entries of `G`. The bound `2^bc` covers the absolute values of the pivot
plan's coefficients and denominator. Under these hypotheses the values in the leaf test
and the candidate entry expressions have absolute value at most `leafLimit m n b bc`.
-/

public section

namespace HadamardCount.Listing.Leaf
open Instructions

/-- Word bit width used for leaf reconstruction and checking. -/
@[expose] def leafWordBits (m n b bc : ℕ) := 16*(m+n+b+bc+10)+8
/-- Upper bound on reconstructed numerators and candidate entries at a leaf. -/
@[expose] def valueCap (m n b bc : ℕ) := (m+n+2)*(2^bc+1)*(2^b+1)
/-- Upper bound on all intermediate integer values evaluated during the leaf check. -/
@[expose] def leafLimit (m n b bc : ℕ) := (m+n+2)*(valueCap m n b bc)^2

theorem leafLimit_fits (m n b bc : ℕ) : leafLimit m n b bc < 2^(leafWordBits m n b bc-1) := by
  let s := m+n+2
  have hs : s ≤ 2^s := (Nat.lt_two_pow_self (n:=s)).le
  have ht (u : ℕ) : 2^u+1 ≤ 2^(u+1) := by
    rw [pow_succ]; have := Nat.one_le_pow u 2 (by decide); omega
  have hV : valueCap m n b bc ≤ 2^(s+(bc+1)+(b+1)) := by
    simp only [pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul hs (ht bc)) (ht b)
  have hL : leafLimit m n b bc ≤ 2^(s+(s+(bc+1)+(b+1))*2) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hV 2)
  apply hL.trans_lt
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  dsimp [s,leafWordBits]; omega

private theorem safeFlag {m E L : ℕ} {G : ZMat m m} {x y : Expr m} {op : Op}
    (ho : op = .le ∨ op = .eq ∨ op = .conj ∨ op = .disj) (h1 : 1≤L)
    (hx : x.safe E L G []) (hy : y.safe E L G []) : (Expr.bin op x y).safe E L G [] := by
  refine ⟨hx,hy,?_⟩
  rcases ho with rfl|rfl|rfl|rfl <;> change (flag _).natAbs ≤ _ <;>
    unfold flag <;> split <;> simp_all

theorem all_leaf_words {m n b bc E : ℕ} (P : Plan m) (D : Alphabet) (G : ZMat m m)
    (Q : ZMat P.r n)
    (hr : P.r≤n) (hG : maxEntry G ≤ 2^b) (hE : E≤2^b)
    (hden : P.den.natAbs ≤ 2^bc) (hc : ∀ i j, (P.coeff i j).natAbs≤2^bc)
    (hQ : ∀ i j, (Q i j).natAbs≤E) :
    let L := leafLimit m n b bc
    (test P D E Q).safe E L G [] ∧ ∀ i j, (cell P Q i j).safe E L G [] := by
  let s := m+n+2
  let V := valueCap m n b bc
  let L := leafLimit m n b bc
  have hs : 1≤s := by dsimp [s]; omega
  have hSV : s≤V := by
    unfold V valueCap s
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _
      (by positivity))
  have hV1 : 1≤V := hs.trans hSV
  have hB : 2^b ≤ V := by
    change 2^b ≤ (s*(2^bc+1))*(2^b+1)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs (Nat.succ_pos _)))
  have hC : 2^bc ≤ V := by
    change 2^bc ≤ (s*(2^bc+1))*(2^b+1)
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hs).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hV2 : V≤V^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hV1
  have h2L : V^2≤L := by change _≤s*V^2; exact Nat.le_mul_of_pos_left _ hs
  have hVL := hV2.trans h2L
  have h1 := hV1.trans hVL
  have hmL : m≤L := (show m≤s by dsimp [s]; omega).trans (hSV.trans hVL)
  have hnL : n≤L := (show n≤s by dsimp [s]; omega).trans (hSV.trans hVL)
  have hRL : P.r≤L := hr.trans hnL
  have Efit : E≤L := hE.trans (hB.trans hVL)
  have lit (z : ℤ) (hz : z.natAbs≤L) : (Expr.lit z : Expr m).safe E L G [] := hz
  have coeffFit i j := lit (P.coeff i j) ((hc i j).trans (hC.trans hVL))
  have qFit i j := lit (Q i j) ((hQ i j).trans Efit)
  have denFit := lit P.den (hden.trans (hC.trans hVL))
  have boundTerm i a j : (P.coeff i a * Q a j).natAbs≤2^bc*2^b := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc i a) ((hQ a j).trans hE)
  have sumV i j : (∑ a, (P.coeff i a * Q a j).natAbs)≤V := by
    calc _ ≤ ∑ _ : Fin P.r, 2^bc*2^b := Finset.sum_le_sum (fun a _ => boundTerm i a j)
         _ = P.r*(2^bc*2^b) := by simp
         _ ≤ s*((2^bc+1)*(2^b+1)) := Nat.mul_le_mul (hr.trans (by dsimp [s]; omega))
           (Nat.mul_le_mul (by omega) (by omega))
         _ = V := by unfold V valueCap s; ring
  have numV i j : (P.numerator Q i j).natAbs≤V :=
    (Int.natAbs_sum_le _ _).trans (sumV i j)
  have numFits i j : (num P Q i j).safe E L G [] := by
    refine ⟨hRL,fun a => ⟨coeffFit i a,qFit a j,?_⟩,?_⟩
    · change (P.coeff i a * Q a j).natAbs≤L
      exact ((Finset.single_le_sum (fun k _ => Nat.zero_le ((P.coeff i k*Q k j).natAbs))
        (Finset.mem_univ a)).trans (sumV i j)).trans hVL
    · exact (sumV i j).trans hVL
  have canV i j : (P.candidate Q i j).natAbs≤V :=
    (Int.natAbs_ediv_le_natAbs ..).trans (numV i j)
  have cellFits i j : (cell P Q i j).safe E L G [] := by
    refine ⟨numFits i j,denFit,?_⟩
    change ((cell P Q i j).eval E G []).natAbs ≤ L
    rw [eval_cell]; exact (canV i j).trans hVL
  have signFit : (Expr.radius : Expr m).safe E L G [] := Efit
  have minusFit := lit (-(E:ℤ)) (by simpa using Efit)
  have eq' {x y : Expr m} := @safeFlag m E L G x y Op.eq (Or.inr (Or.inl rfl)) h1
  have le' {x y : Expr m} := @safeFlag m E L G x y Op.le (Or.inl rfl) h1
  have and' {x y : Expr m} := @safeFlag m E L G x y Op.conj (Or.inr (Or.inr (Or.inl rfl))) h1
  have or' {x y : Expr m} := @safeFlag m E L G x y Op.disj (Or.inr (Or.inr (Or.inr rfl))) h1
  have all' {k : ℕ} {f : Fin k → Expr m} (hk : k≤L) (h : ∀ i, (f i).safe E L G []) :
      (Expr.all k f).safe E L G [] := ⟨hk,h1,h⟩
  have letterFits i j : (letter D (cell P Q i j)).safe E L G [] := by
    cases D with
    | integers => exact lit 1 h1
    | sign => exact or' (eq' (cellFits i j) (lit 1 h1)) (eq' (cellFits i j) (lit (-1) h1))
    | ternary => exact or' (eq' (cellFits i j) (lit (-1) h1))
                  (or' (eq' (cellFits i j) (lit 0 (Nat.zero_le _))) (eq' (cellFits i j) (lit 1 h1)))
  have freshFits i j : (freshGram P Q i j).safe E L G [] := by
    have prod k : (P.candidate Q i k * P.candidate Q j k).natAbs ≤ V^2 := by
      rw [Int.natAbs_mul,pow_two]; exact Nat.mul_le_mul (canV i k) (canV j k)
    refine ⟨hnL,fun k => ⟨cellFits i k,cellFits j k,?_⟩,?_⟩
    · simpa only [Expr.eval,Op.act,eval_cell] using (prod k).trans h2L
    · simp only [Expr.eval,Op.act,eval_cell]
      calc _ ≤ ∑ _ : Fin n, V^2 := Finset.sum_le_sum fun k _ => prod k
           _ = n*V^2 := by simp
           _ ≤ L := Nat.mul_le_mul_right _ (by dsimp [s]; omega : n≤s)
  refine ⟨?_,cellFits⟩
  unfold test
  refine and' (all' hmL (fun i => all' hnL (fun j => eq' ?_ (numFits i j))))
    (and' (all' hRL (fun i => all' hnL (fun j => eq' (cellFits (P.row i) j) (qFit i j))))
    (and' (all' hmL (fun i => all' hmL (fun j => eq' (freshFits i j) ?_)))
    (all' hmL (fun i => all' hnL (fun j => and' (letterFits i j)
        (and' (le' minusFit (cellFits i j)) (le' (cellFits i j) signFit)))))))
  · refine ⟨denFit,cellFits _ _,?_⟩
    simp only [Expr.eval,Op.act,eval_cell,Int.natAbs_mul]
    exact (Nat.mul_le_mul (hden.trans hC) (canV _ _)).trans (by simpa only [←pow_two] using h2L)
  · exact ((entry_le G _ _).trans hG).trans (hB.trans hVL)

end HadamardCount.Listing.Leaf
