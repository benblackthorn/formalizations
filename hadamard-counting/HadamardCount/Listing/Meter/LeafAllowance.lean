/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.LeafWidth
public import HadamardCount.Listing.Meter.SizePolynomial

/-!
# The allowance of the leaf check

`testCost m n r` bounds the instructions of the leaf check with `r` pivot rows.
`outputOps m n r` covers computing, addressing and writing the output entries.
`leafOps` adds the checker's instruction count to that allowance. `leafTime` multiplies
the sum by `accessOps m n` for reading the arrays and by `(W+1)^2` at the
leaf width `W = leafWordBits m n b bc`, and `leafSpace` is `32 + m^2 + mn + rn` words plus
four words per word instruction, at `W+1` bits each. `leafTime_le` and `leafSpace_le` bound
them for `r ≤ n` by the polynomials `leafTimePoly` and `leafSpacePoly`.
-/

public section

namespace HadamardCount.Listing.Leaf
open Instructions

/-- Instruction-count bound for an `Expr.all` loop of `k` steps with body cost `t`. -/
@[expose] def allCost (k t : ℕ) := 2+k*(t+3)
/-- Instruction-count bound for computing one reconstructed numerator with `r` pivots. -/
@[expose] def numCost (r : ℕ) := allCost r 3
/-- Instruction-count bound for computing one candidate entry with `r` pivots. -/
@[expose] def cellCost (r : ℕ) := numCost r+2
/-- Instruction-count bound for one Gram entry of length `n` reconstructed from `r` pivots. -/
@[expose] def freshCost (n r : ℕ) := allCost n (2*cellCost r+1)
/-- Instruction-count bound for checking alphabet membership and entry bounds on one cell. -/
@[expose] def boundCost (r : ℕ) := (3*cellCost r+15) + (cellCost r+2+(cellCost r+2)+1) + 1
/-- Instruction-count bound for the leaf check `test` on an `m × n` matrix with `r` pivots. -/
@[expose] def testCost (m n r : ℕ) :=
  allCost m (allCost n (1+cellCost r+1+numCost r+1)) +
  (allCost r (allCost n (cellCost r+2)) +
  (allCost m (allCost m (freshCost n r+4)) + allCost m (allCost n (boundCost r))+1)+1)+1

@[simp] private theorem nops {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i : Fin m) (j : Fin n) :
    (num P Q i j).ops 0 = numCost P.r := by
  simp [num,numCost,allCost,Expr.ops]
@[simp] private theorem cops {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i : Fin m) (j : Fin n) :
    (cell P Q i j).ops 0 = cellCost P.r := by
  simp only [cell,Expr.ops,nops,cellCost]
@[simp] private theorem fops {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) (i j : Fin m) :
    (freshGram P Q i j).ops 0 = freshCost n P.r := by
  simp [freshGram,Expr.ops,cops,freshCost,allCost,two_mul,Nat.add_assoc]

private theorem allCost_bound {m k : ℕ} (f : Fin k → Expr m) (c : ℕ)
    (h : ∀ i, (f i).ops 0 ≤ c) : (Expr.all k f).ops 0 ≤ allCost k c := by
  unfold allCost
  refine Nat.add_le_add_left ?_ _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.add_le_add_right (h i) 3)

private theorem bops {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (Q : ZMat P.r n) (i : Fin m)
    (j : Fin n) :
    (bounded D E (cell P Q i j)).ops 0 ≤ boundCost P.r := by
  cases D <;> simp only [bounded,letter,Expr.ops,cops,boundCost] <;> omega

private theorem tops {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (Q : ZMat P.r n) :
    (test P D E Q).ops 0 ≤ testCost m n P.r := by
  unfold test testCost
  change _+(_+(_+_+1)+1)+1 ≤ _+(_+(_+_+1)+1)+1
  gcongr
  all_goals
    apply allCost_bound
    intro i
    apply allCost_bound
    intro j
  · simp only [Expr.ops,cops,nops,le_refl]
  · simp only [Expr.ops,cops]; omega
  · simp only [Expr.ops,fops]; omega
  · exact bops P D E Q i j

/-- Per-instruction array-access multiplier for reading pivot rows, coefficients, and `G`. -/
@[expose] def accessOps (m n : ℕ) := 32+(m+n+2)^2+coordWork n n
/-- Instruction-count allowance for computing, addressing, and writing an `m × n` output. -/
@[expose] def outputOps (m n r : ℕ) := 8+m*(4+n*(cellCost r+4))
/-- Total leaf instruction count: the leaf test instructions plus `outputOps`. -/
@[expose] def leafOps {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (Q : ZMat P.r n) :=
  (test P D E Q).ops 0 + outputOps m n P.r
/-- Uniform upper bound on `leafOps` when `r ≤ n`. -/
@[expose] def opBound (m n : ℕ) := testCost m n n + outputOps m n n

/-- `outputOps` covers computing, addressing and writing every entry of an accepted matrix.
It is part of `leafOps`, so the meter charges it at every tested leaf. -/
theorem materialize_ops_le {m n : ℕ} (P : Plan m) (Q : ZMat P.r n) :
    (∑ i : Fin m, ∑ j : Fin n, ((cell P Q i j).ops 0+4)) ≤ outputOps m n P.r := by
  simp only [cops,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    outputOps,Nat.mul_add]
  omega

theorem leafOps_le {m n : ℕ} (P : Plan m) (D : Alphabet) (E : ℕ) (Q : ZMat P.r n)
    (hr : P.r≤n) :
    leafOps P D E Q ≤ opBound m n := by
  apply (Nat.add_le_add_right (tops P D E Q) _).trans
  unfold opBound testCost outputOps freshCost boundCost cellCost numCost allCost
  gcongr

/-- The leaf time multiplies `leafOps` by the factor `accessOps` for reading the arrays and by
`(W+1)^2` per word instruction. `leafOps` includes the output allowance at every tested
leaf. -/
@[expose] def leafTime {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (Q : ZMat P.r n) :=
  (leafWordBits m n b bc+1)^2*accessOps m n*leafOps P D E Q
/-- Peak bit-space charge at a tested leaf `Q`. -/
@[expose] def leafSpace {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (Q : ZMat P.r n) :=
  (leafWordBits m n b bc+1)*(32+m*m+m*n+P.r*n+4*leafOps P D E Q)
/-- Polynomial bit-time upper bound for a single tested leaf when `r ≤ n`. -/
@[expose] def leafTimePoly (m n b bc : ℕ) :=
  (leafWordBits m n b bc+1)^2*accessOps m n*opBound m n
/-- Polynomial bit-space upper bound for a single tested leaf when `r ≤ n`. -/
@[expose] def leafSpacePoly (m n b bc : ℕ) :=
  (leafWordBits m n b bc+1)*(32+m*m+m*n+n*n+4*opBound m n)

theorem leafTime_le {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (Q : ZMat P.r n)
    (hr : P.r≤n) :
    leafTime P D E b bc Q ≤ leafTimePoly m n b bc :=
  Nat.mul_le_mul_left _ (leafOps_le P D E Q hr)
theorem leafSpace_le {m n : ℕ} (P : Plan m) (D : Alphabet) (E b bc : ℕ) (Q : ZMat P.r n)
    (hr : P.r≤n) :
    leafSpace P D E b bc Q ≤ leafSpacePoly m n b bc := by
  unfold leafSpace leafSpacePoly
  have h := leafOps_le P D E Q hr
  gcongr

private theorem opBound_poly : Polynomial3 (fun m n _ => opBound m n) := by
  have : IsPolynomial3 (fun _ n _ => numCost n) := by
    unfold numCost allCost; exact inferInstance
  have : IsPolynomial3 (fun _ n _ => cellCost n) := by
    unfold cellCost; exact inferInstance
  have : IsPolynomial3 (fun _ n _ => freshCost n n) := by
    unfold freshCost allCost; exact inferInstance
  have : IsPolynomial3 (fun _ n _ => boundCost n) := by
    unfold boundCost; exact inferInstance
  have : IsPolynomial3 (fun m n _ => testCost m n n) := by
    unfold testCost allCost; exact inferInstance
  have : IsPolynomial3 (fun m n _ => outputOps m n n) := by
    unfold outputOps; exact inferInstance
  unfold opBound
  exact polynomial3_of_inst

theorem leafTimePoly_poly {b : ℕ → ℕ → ℕ → ℕ} (h : Polynomial3 b) :
    Polynomial3 (fun m n x => leafTimePoly m n x (b m n x)) := by
  have : IsPolynomial3 b := ⟨h⟩
  have : IsPolynomial3 (fun m n _ => opBound m n) := ⟨opBound_poly⟩
  unfold leafTimePoly leafWordBits accessOps coordWork
  exact polynomial3_of_inst

theorem leafSpacePoly_poly {b : ℕ → ℕ → ℕ → ℕ} (h : Polynomial3 b) :
    Polynomial3 (fun m n x => leafSpacePoly m n x (b m n x)) := by
  have : IsPolynomial3 b := ⟨h⟩
  have : IsPolynomial3 (fun m n _ => opBound m n) := ⟨opBound_poly⟩
  unfold leafSpacePoly leafWordBits
  exact polynomial3_of_inst

end HadamardCount.Listing.Leaf
