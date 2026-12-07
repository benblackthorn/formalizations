/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.TranslateBall
import HadamardCount.LatticePoints.Gaussian.TranslateCount

/-!
# A logarithmic bound on the points of a translate in a ball

A closed ball of radius below `1/2` contains at most one point of a translate of a weakly
stable lattice (`weaklyStable_translateBall_small`). In rank `n`, `TranslateCount`
gives a binomial bound with degree `1 + ⌈64πr√n/log 2⌉` at radius `r ≥ 0`. Let
`A > 0`, `N ≥ 1`, `D ≥ 1` and `h ≥ 1`, and suppose the lattice has rank at most
`hN`. These bounds give
`log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)` for the number `M`
of points of a translate in a ball of radius `A√N/D`.
-/

public section

noncomputable section
open Set Module MeasureTheory
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- For a weakly stable lattice `L` of full rank in `E` with `dim E ≤ hN`, `A > 0`, `N ≥ 1`,
`D ≥ 1` and `h ≥ 1`, a closed ball of radius `A√N/D` contains `M` points of `t + L`, where
`log max(1, M) ≤ (1 + (10 + 128π/log 2)A)(√h N/D) log(3√h D)`. -/
theorem weaklyStable_translateBall_scaled_log {k:ℕ} (b:Basis (Fin k) ℝ E)
    (H:WeaklyStableGram 1 (Submodule.span ℤ (Set.range b))) (t c:E)
    (A N D h:ℝ) (hA:0<A) (hN:1≤N) (hD:1≤D) (hh:1≤h)
    (hn:(finrank ℝ E:ℝ)≤h*N) :
    Real.log (max 1 ((translateBall (Submodule.span ℤ (Set.range b)) t c
      (A*Real.sqrt N/D)).ncard:ℝ)) ≤ (1+(10+128*Real.pi/Real.log 2)*A) *
        (Real.sqrt h*N/D) * Real.log (3*(Real.sqrt h*D)) := by
  let n:=finrank ℝ E
  let L:=Submodule.span ℤ (Set.range b)
  let r:=A*Real.sqrt N/D
  let U:=Real.sqrt h*N/D
  let T:=Real.sqrt h*D
  let Hc:=64*Real.pi/Real.log 2
  let S:=translateBall L t c r
  let Z:=Real.log (3*T)
  change Real.log (max 1 (S.ncard:ℝ))≤(1+(10+128*Real.pi/Real.log 2)*A)*U*Z
  have hN0 : 0<N := by linarith
  have hh0 : 0<h := by linarith
  have hD0 : 0<D := by linarith
  have hsh : 1≤Real.sqrt h := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hsN : 1≤Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have ht : 1≤T := one_le_mul_of_one_le_of_one_le hsh hD
  have hU : 0≤U := by dsimp [U]; positivity
  have hr : 0≤r := by dsimp [r]; positivity
  have hC0 : 0<Hc := by dsimp [Hc]; positivity
  have hconst : 0≤1+(10+128*Real.pi/Real.log 2)*A := by positivity
  by_cases hs : r<1/2
  · have hsmall : (S.ncard:ℝ)≤1 := by
      exact_mod_cast weaklyStable_translateBall_small H (x:=t) (c:=c) hs
    rw [max_eq_left hsmall,Real.log_one]
    exact mul_nonneg (mul_nonneg hconst hU) (by linarith [one_le_log_three_mul ht])
  have hns : (n:ℝ)≤T*U := by
    dsimp only [T,U]; rw [show Real.sqrt h*D*(Real.sqrt h*N/D)=h*N by
      field_simp; ring_nf; rw [Real.sq_sqrt hh0.le]]
    exact hn
  have hroot : Real.sqrt (n:ℝ)≤Real.sqrt h*Real.sqrt N :=
    (Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_mul hh0.le N)
  have hmid : r*Real.sqrt (n:ℝ)≤A*U := by
    calc _ ≤ r*(Real.sqrt h*Real.sqrt N) := mul_le_mul_of_nonneg_left hroot hr
         _ = _ := by dsimp only [r,U]; field_simp; ring_nf; rw [Real.sq_sqrt hN0.le]
  have hAU : 1/2≤A*U := by
    refine (not_lt.mp hs).trans ?_
    dsimp only [r,U]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hD0.le
    gcongr
    calc Real.sqrt N ≤ N := by
           nlinarith [Real.sq_sqrt hN0.le, mul_nonneg (Real.sqrt_nonneg N) (sub_nonneg.mpr hsN)]
         _ ≤ Real.sqrt h*N := le_mul_of_one_le_left hN0.le hsh
  let P:=2*(2*Real.pi*r*(16*Real.sqrt (n:ℝ)))/Real.log 2
  let d:=⌈P⌉₊+1
  have hP : P=Hc*(r*Real.sqrt (n:ℝ)) := by dsimp [P,Hc]; ring
  have hP0 : 0≤P := hP.symm ▸ mul_nonneg hC0.le (mul_nonneg hr (Real.sqrt_nonneg _))
  have hd : 0<d := Nat.succ_pos _
  have hdhi : (d:ℝ)≤(Hc+4)*(A*U) := by
    have hceil := Nat.ceil_lt_add_one hP0
    have hp := mul_le_mul_of_nonneg_left hmid hC0.le
    change ((⌈P⌉₊+1:ℕ):ℝ)≤_
    push_cast; rw [←hP] at hp; linarith
  have hb : S.ncard≤2*(n+d).choose d := weaklyStable_translateBall_ncard b H t c r hr
  have hone : 1 ≤ 2 * A * U := by linarith only [hAU]
  calc
    _ ≤ (2 * A * U + 2 * ((Hc + 4) * (A * U)) + U) * Z :=
      log_count_le_of_choose hd ht hU hns hb hone hdhi
    _ = _ := by dsimp only [Hc]; ring

end HadamardCount.LatticePoints
