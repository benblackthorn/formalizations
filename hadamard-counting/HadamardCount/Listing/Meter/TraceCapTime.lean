/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.TimeTransfer
import HadamardCount.Listing.Meter.TraceBound

/-!
# Time of the depth-first search under the trace bound and for the finite alphabets

`traceTime` bounds the time of the search on every input with `tr G ≤ K^2 n^2` by
`exp (C * Counting.singleScaleTraceCapRate n) * timePolynomial m n (gramBits G) +
4 (boundBits B + 1)^2`, from Theorem 3.3 for `n ≥ 2` and from Theorem 3.1 for `n = 1`; an
input with a negative diagonal entry has no passing prefix. `finiteTime` gives the bound
with `exp (C * perRowRate n)` for signs and ternary entries on every input, with an absolute
`C`, from Theorem 3.1 with `K = 1`. Inputs with no column are treated apart.
-/

public section

namespace HadamardCount.Listing
open Instructions

private theorem charge_negative {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
    (h : ¬∀ i, 0≤G i i) {T : ℝ} (hT : 1≤T) :
    (bitTime n D B G:ℝ) ≤ T*(timePolynomial m n (gramBits G):ℝ)+4*((boundBits B:ℝ)+1)^2 :=
      by
  apply time_of_product D B G (N:=0) hT
  · intro j _; rw [widths_negative (clippedBound D B G) n j D G h]; simp
  · simpa using zero_le_one.trans hT

theorem traceTime (hs : Counting.MultiscalePerRowBound) (ht : Counting.SingleScaleTraceCapBound)
    (K : ℝ) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      ((Matrix.trace G:ℤ):ℝ)≤K^2*(n:ℝ)^2 →
      (bitTime n D B G:ℝ) ≤
        Real.exp (C*Counting.singleScaleTraceCapRate n)*(timePolynomial m n (gramBits G):ℝ) +
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := widths_traceCap ht K hK
  obtain ⟨d,hd,F⟩ := row_scans_perRow K hK
  obtain ⟨e,he,P⟩ := perRowTime hs K hK
  obtain ⟨A,hA,S⟩ := perRowRate_le_traceCapRate
  let C := c+(d+e)*A
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro m n D B G hcap
  have hR := traceCapRate_nonneg n
  have expC := Real.one_le_exp (mul_nonneg hC.le hR)
  by_cases hz : n=0
  · subst n; exact time_zero_columns D B G expC
  have hn : 1≤n := by omega
  by_cases hdiag : ∀i,0≤G i i
  · have hdiag' (i : Fin m) : (G i i:ℝ)≤K^2*(n:ℝ)^2 :=
      (Int.cast_le.mpr (show G i i≤Matrix.trace G from
        Finset.single_le_sum (f:=fun j => G j j) (fun j _ => hdiag j)
          (Finset.mem_univ i))).trans hcap
    by_cases h1 : n=1
    · subst n
      have hrow : PerRowCap 1 G K := by intro i; simpa using hdiag' i
      apply (P D B G hrow).trans
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      have hw := mul_le_mul_of_nonneg_left (S 1) he.le
      have hcoef : e*A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hd.le hA.le]
      nlinarith [mul_le_mul_of_nonneg_right hcoef hR]
    · have hn2 : 2≤n := by omega
      let E := clippedBound D B G
      have hE : (E:ℝ)≤K^2*(n:ℝ)^2 := (Nat.cast_le.mpr (clippedBound_le_maxDiag D B G)).trans
        (maxDiag_le_real G (by positivity) hdiag')
      apply time_of_product D B G expC (fun j hj => H hn2 hj.le E D G hdiag hcap)
      apply (mul_le_mul_of_nonneg_right (F n E hn hE) (Real.exp_pos _).le).trans
      rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
      have hcoef : d*A+c≤C := by dsimp [C]; nlinarith [mul_nonneg he.le hA.le]
      have hw := mul_le_mul_of_nonneg_left (S n) hd.le
      nlinarith [mul_le_mul_of_nonneg_right hcoef hR]
  · exact charge_negative D B G hdiag expC

/-- For signs and ternary entries the time of the search is at most
`exp (C * perRowRate n) * timePolynomial m n (gramBits G) + 4 (boundBits B + 1)^2` on every
input, with an absolute `C`: the clipped entry bound is at most `1`, so a row has at most
`3^n` codes, and `widths_finite` bounds the passing prefixes. -/
theorem finiteTime (hs : Counting.MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n : ℕ} (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      (D = .sign ∨ D = .ternary) →
      (bitTime n D B G:ℝ) ≤
        Real.exp (C*perRowRate n)*(timePolynomial m n (gramBits G):ℝ) +
        4*((boundBits B:ℝ)+1)^2 := by
  obtain ⟨c,hc,H⟩ := widths_finite hs
  obtain ⟨d,hd,F⟩ := row_scans_perRow 1 le_rfl
  refine ⟨d+c,add_pos hd hc,?_⟩
  intro m n D B G hD
  have hT := Real.one_le_exp (mul_nonneg (add_pos hd hc).le (perRowRate_nonneg n))
  by_cases hz : n=0
  · subst n; exact time_zero_columns D B G hT
  have hn : 1≤n := by omega
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  let E := clippedBound D B G
  have hE : (E:ℝ)≤1 := Nat.cast_le_one.mpr (clippedBound_le_one hD B G)
  have hq := F n E hn (by nlinarith [sq_nonneg ((n:ℝ)-1)])
  apply time_of_product D B G hT (fun j hj => H hn hj.le E D G hD)
  apply (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

end HadamardCount.Listing
