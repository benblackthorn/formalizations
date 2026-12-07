/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SparseCode

/-!
# The cost of the sparse table

All anchors share one sparse table, so its factor `(n² (2n + 1) + 1)^{⌊n²/(h+1)²⌋}`
enters the count once. Under the hypotheses of `sparseTable_cost`, the count with letters
in `[-h, h]` and the table is at most `exp(1084 n² ℓ² / L)`, where `h = ⌈L⌉`.
-/

public section

namespace HadamardCount.SingleScale

private theorem pow_exp {x y : ℝ} (k : ℕ) (hx : 0<x)
    (h : (k:ℝ)*Real.log x ≤ y) : x^k ≤ Real.exp y := by
  rw [←Real.rpow_natCast, Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm (Real.log x)] using h)

/-- `2^x ≤ e^x` for `x ≥ 0`. -/
theorem two_exp {x : ℝ} (hx : 0≤x) : (2:ℝ)^x ≤ Real.exp x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.mpr
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simpa using (mul_le_mul_of_nonneg_right h hx)

/-- Let `L = log(n + 3)`, `ℓ = log L` and `h = ⌈L⌉`. Suppose that `n, L, ℓ ≥ 1000`,
`S ≤ 40 n ℓ / L` and `F ≥ 0`. If `(S + 1) (n 2ⁿ)^S F ≤ 2^{1000 n² ℓ / L}`, then
`(S + 1) (n (2h + 1)^n)^S (n² (2n + 1) + 1)^{⌊n²/(h+1)²⌋} F ≤ exp(1084 n² ℓ² / L)`. -/
theorem sparseTable_cost {n S : ℕ} {F L e : ℝ} (hn : 1000≤n)
    (hL : L=Real.log ((n:ℝ)+3)) (he : e=Real.log L)
    (h1 : 1000≤L) (h2 : 1000≤e)
    (hS : (S:ℝ)≤40*(n:ℝ)*e/L) (hF : 0≤F)
    (hcore : ((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S*F ≤ (2:ℝ)^(1000*(n:ℝ)^2*e/L)) :
    let h := Nat.ceil L
    ((S:ℝ)+1)*((n:ℝ)*((2*h+1:ℕ):ℝ)^n)^S*
       ((sparseTablePlaceChoices n:ℕ):ℝ)^(n^2/(h+1)^2)*F ≤ Real.exp (1084*(n:ℝ)^2*e^2/L) := by
  let h := Nat.ceil L
  let a : ℝ := ((2*h+1:ℕ):ℝ)
  let M := n^2/(h+1)^2
  let Q : ℝ := sparseTablePlaceChoices n
  let v := (n:ℝ)^2*e^2/L
  have ln : 0<L := by linarith
  have ep : 0<e := by linarith
  have en : 1≤e^2 := by nlinarith
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0<a := by dsimp [a]; positivity
  have hypo : (h:ℝ) ≤ L+1 := (Nat.ceil_lt_add_one ln.le).le
  have hal : Real.log a ≤ 2*e := by
    have hl : a ≤ L^2 := by dsimp [a]; push_cast; nlinarith
    calc _ ≤ Real.log (L^2) := Real.log_le_log ha hl
         _ = 2*e := by rw [Real.log_pow,he]; norm_num
  have hq : 0<Q := by dsimp [Q,sparseTablePlaceChoices]; positivity
  have hql : Real.log Q ≤ 4*L := by
    have hl : Q ≤ ((n:ℝ)+3)^4 := by
      dsimp [Q,sparseTablePlaceChoices]; push_cast
      nlinarith only [hn',pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3,
        pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4, sq_nonneg (n:ℝ)]
    calc _ ≤ Real.log (((n:ℝ)+3)^4) := Real.log_le_log hq hl
         _ = 4*L := by rw [Real.log_pow,hL]; norm_num
  have hS' := (le_div_iff₀ ln).mp hS
  have lo : a^(n*S) ≤ Real.exp (80*v) := by
    apply pow_exp _ ha; push_cast
    change (n:ℝ)*S*Real.log a ≤ 80*((n:ℝ)^2*e^2/L)
    rw [←mul_div_assoc,le_div_iff₀ ln]
    calc _ ≤ ((n:ℝ)*S)*(2*e)*L := by gcongr
         _ = ((n:ℝ)*(2*e))*((S:ℝ)*L) := by ring
         _ ≤ ((n:ℝ)*(2*e))*(40*(n:ℝ)*e) := mul_le_mul_of_nonneg_left hS' (by positivity)
         _ = _ := by ring
  have hM : (M:ℝ)*L^2 ≤ (n:ℝ)^2 := by
    have hm : M*(h+1)^2 ≤ n^2 := Nat.div_mul_le_self _ _
    have hc : L ≤ (h:ℝ)+1 := (Nat.le_ceil L).trans (by linarith)
    calc _ ≤ (M:ℝ)*((h:ℝ)+1)^2 := by gcongr
         _ ≤ _ := by exact_mod_cast hm
  have hi : Q^M ≤ Real.exp (4*v) := by
    apply pow_exp _ hq; change _ ≤ 4*((n:ℝ)^2*e^2/L)
    rw [←mul_div_assoc,le_div_iff₀ ln]
    calc _ ≤ (M:ℝ)*(4*L)*L := by gcongr
         _ = 4*((M:ℝ)*L^2) := by ring
         _ ≤ 4*(n:ℝ)^2 := by linarith
         _ ≤ 4*((n:ℝ)^2*e^2) := by
           nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr en)]
  have hmain : ((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S*F ≤ Real.exp (1000*v) := by
    refine hcore.trans ((two_exp (by positivity)).trans (Real.exp_le_exp.mpr ?_))
    dsimp [v]; rw [←mul_div_assoc]; apply div_le_div_of_nonneg_right _ ln.le
    have ee : e≤e^2 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr ee)]
  have hnm : (n:ℝ)^S ≤ ((n:ℝ)*(2:ℝ)^n)^S := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ _
    simpa using (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n))
      (Nat.cast_nonneg (α:=ℝ) n))
  change ((S:ℝ)+1)*((n:ℝ)*a^n)^S*Q^M*F ≤ _
  calc _ = (((S:ℝ)+1)*(n:ℝ)^S*F)*a^(n*S)*Q^M := by rw [mul_pow,pow_mul]; ring
       _ ≤ (((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S*F)*a^(n*S)*Q^M := by gcongr
       _ ≤ Real.exp (1000*v)*Real.exp (80*v)*Real.exp (4*v) := by gcongr
       _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; dsimp [v]; ring

end HadamardCount.SingleScale
