/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.RegionBounds
import HadamardCount.PartialHadamard.Survival.NearScore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-!
# Step 3 of the proof of Lemma 4.2: the sum over supports

The sum of `innerRegion_explicit_bound` with `B(s) = 2500 (max(t, 10) + s (1 + log(n/s)))`
over support sizes `1 ≤ s ≤ L` is at most `1/100`. This holds for `n ≥ 10^32`, `k ≤ n`,
`L ≤ min(n, 160000 k)` and `k, t ≤ c_* n / log n`.
-/

public section

namespace HadamardCount.PartialHadamard

/-- `B(s) = 2500 (max(t, 10) + s (1 + log(n/s)))`, the coefficient of `‖θ‖²` in the
bound `restricted_column_normSq_of_netSumLe` for a support of size `s`. -/
@[expose]
noncomputable def innerNormBound (n t s : ℕ) : ℝ :=
  (2500:ℝ)*(((max t 10 : ℕ) : ℝ)+(s:ℝ)*(1+Real.log ((n:ℝ)/(s:ℝ))))

private theorem log_shift_le_fourth_root {x : ℝ} (hx : 0<x) :
    1+Real.log x ≤ 4*Real.sqrt (Real.sqrt x) := by
  have hq := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hx)
  have h := Real.log_le_sub_one_of_pos hq
  have he : Real.log x = 4*Real.log (Real.sqrt (Real.sqrt x)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx.le]
    ring
  linarith

private theorem log_shift_sq_le_sqrt {x : ℝ} (hx : 1≤x) :
    (1+Real.log x)^2 ≤ 16*Real.sqrt x := by
  have hp : 0<x := by linarith
  have h := (sq_le_sq₀ (by linarith [Real.log_nonneg hx])
    (by positivity : 0≤4*Real.sqrt (Real.sqrt x))).mpr (log_shift_le_fourth_root hp)
  rwa [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), show (4:ℝ)^2=16 by norm_num] at h

/-- For `n ≥ 10^32`, `t log n ≤ n / 10^19` implies `max(t, 10) log n ≤ n / 10^19`. -/
theorem max_height_bound {n t : ℕ} (hn : 10^32≤n)
    (ht : (t:ℝ)*Real.log (n:ℝ) ≤ (n:ℝ)/10^19) :
    ((max t 10:ℕ):ℝ)*Real.log (n:ℝ) ≤ (n:ℝ)/10^19 := by
  have hn' : (10:ℝ)^32≤(n:ℝ) := by exact_mod_cast hn
  have hN : (0:ℝ)<(n:ℝ) := by linarith
  by_cases hh : 10≤t
  · rwa [max_eq_left hh]
  rw [max_eq_right (by omega : t≤10)]
  let q := Real.sqrt (Real.sqrt (n:ℝ))
  have hQ : (10:ℝ)^8≤q := by
    apply (Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)).2
    exact (Real.le_sqrt (by positivity) hN.le).2 (by norm_num at hn' ⊢; exact hn')
  have hQQ : q^4=(n:ℝ) := by
    dsimp [q]
    rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hN.le]
  have hhQ := pow_le_pow_left₀ (by positivity : 0≤(10:ℝ)^8) hQ 3
  have hbig : (40:ℝ)*10^19≤q^3 :=
    (show (40:ℝ)*10^19≤((10:ℝ)^8)^3 by norm_num).trans hhQ
  have hProd := mul_le_mul_of_nonneg_right hbig (show 0≤q by positivity)
  have hlog := log_shift_le_fourth_root hN
  nlinarith [hQQ, hProd, hlog]

/-- For `n ≥ 10^32`, `k log n, t log n ≤ n / 10^19` and `1 ≤ s ≤ 160000 k`, `B(s) ≤ n/2`. -/
theorem innerNormBound_le_half {k n t s : ℕ} (hn : 10^32≤n)
    (hK : (k:ℝ)*Real.log (n:ℝ)≤(n:ℝ)/10^19)
    (hT : (t:ℝ)*Real.log (n:ℝ)≤(n:ℝ)/10^19)
    (hs : 1≤s) (hsk : s≤160000*k) :
    innerNormBound n t s≤(n:ℝ)/2 := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs' : (1:ℝ)≤(s:ℝ) := by exact_mod_cast hs
  have hsk' : (s:ℝ)≤160000*(k:ℝ) := by exact_mod_cast hsk
  have hl := log_ge_one_of_large (show 3≤n by omega)
  have hH := max_height_bound hn hT
  have hB : Real.log ((n:ℝ)/(s:ℝ))≤Real.log (n:ℝ) := by
    apply Real.log_le_log (by positivity)
    exact div_le_self hn'.le hs'
  have hM := mul_le_mul_of_nonneg_left hB (by positivity : 0≤(s:ℝ))
  have hA := mul_le_mul_of_nonneg_left hl (by positivity : 0≤((max t 10:ℕ):ℝ))
  have hMass := mul_le_mul_of_nonneg_right hsk' (show 0≤Real.log (n:ℝ) by linarith)
  unfold innerNormBound
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0≤(s:ℝ))]

private theorem mul_one_add_log_sq_le {n k s : ℝ} (hn : 0<n) (hs : 1≤s)
    (hsn : s≤n) (hsk : s≤160000*k)
    (hK : k*Real.log n≤n/10^19) (hlog : 1≤Real.log n) (hk : 0≤k) :
    s*(1+Real.log (n/s))^2≤n/320000 := by
  have hs0 : 0<s := by linarith
  let q := Real.sqrt (n/s)
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hq2 : q^2=n/s := Real.sq_sqrt (by positivity)
  have hL := log_shift_sq_le_sqrt ((le_div_iff₀ hs0).2 (by linarith : 1*s≤n))
  have hsBound : s≤160000*(n/10^19) := by
    have hK' := (mul_le_mul_of_nonneg_left hlog hk).trans hK
    exact hsk.trans (by linarith)
  have hQ : 0≤n/320000 := by positivity
  have hp1 : (16*s*q)^2 = 256*s*n := by
    rw [mul_pow, hq2]
    field_simp [hs0.ne']
    ring
  have hp2 : 256*s*n ≤ (n/320000)^2 := by
    have hi := mul_le_mul_of_nonneg_right hsBound hn.le
    nlinarith [sq_nonneg n]
  have hSmall := (sq_le_sq₀ (show 0≤16*s*q by positivity) hQ).1
    (by rw [hp1]; exact hp2)
  exact (mul_le_mul_of_nonneg_left hL hs0.le).trans (by
    simpa [q, mul_assoc, mul_comm, mul_left_comm] using hSmall)

private theorem log_count_exponent_le {n k H s : ℝ}
    (hn : (10:ℝ)^32≤n) (hs : 1≤s) (hsn : s≤n) (hsk : s≤160000*k)
    (hk : 0≤k) (hH : 0<H) (hlog : 1≤Real.log n)
    (hK : k*Real.log n≤n/10^19) (hT : H*Real.log n≤n/10^19) :
    let L := 1+Real.log (n/s)
    4*s*L-(1:ℝ)/20000*n*s/(H+s*L) ≤ -4*Real.log n := by
  let L := 1+Real.log (n/s)
  have hn0 : 0<n := by linarith
  have hs0 : 0<s := by linarith
  have hLog0 : 0≤Real.log n := by linarith
  have hL1 : 1≤L := by
    unfold L
    linarith [Real.log_nonneg ((le_div_iff₀ hs0).2 (by linarith : 1*s≤n))]
  have hL0 : 0<L := by linarith
  have hLn : L≤1+Real.log n := by
    unfold L
    linarith [Real.log_le_log (show 0<n/s by positivity) (div_le_self hn0.le hs)]
  have hDen : 0<H+s*L := by positivity
  change 4*s*L-(1:ℝ)/20000*n*s/(H+s*L) ≤ _
  by_cases hcase : s*L≤H
  · have hUp : 12*Real.log n≤(1:ℝ)/20000*n/(H+s*L) := by
      apply (le_div_iff₀ hDen).2
      have hPos := mul_le_mul_of_nonneg_right (show H+s*L≤2*H by linarith) hLog0
      nlinarith [hPos]
    have hLo := mul_le_mul_of_nonneg_left hUp hs0.le
    have hLTwo : L≤2*Real.log n := by linarith
    have hL := mul_le_mul_of_nonneg_left hLTwo hs0.le
    rw [show (1:ℝ)/20000*n*s/(H+s*L) = s*((1:ℝ)/20000*n/(H+s*L)) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hs hLog0]
  · have hb : s*L^2≤n/320000 := mul_one_add_log_sq_le hn0 hs hsn hsk hK hlog hk
    have h₁ : 4*s*L≤(1:ℝ)/20000*n/(4*L) := by
      apply (le_div_iff₀ (by positivity : 0<4*L)).2
      nlinarith
    have hDenBound : H+s*L≤2*s*L := by linarith
    have h₂ : (1:ℝ)/20000*n/(2*L)≤(1:ℝ)/20000*n*s/(H+s*L) := by
      have h := div_le_div_of_nonneg_left (show 0≤(1:ℝ)/20000*n*s by positivity) hDen hDenBound
      rw [show 2*s*L = (2*L)*s by ring, mul_div_mul_right _ _ hs0.ne'] at h
      exact h
    have h₃ : 4*Real.log n≤(1:ℝ)/20000*n/(4*L) := by
      apply (le_div_iff₀ (by positivity : 0<4*L)).2
      have hSq := log_shift_sq_le_sqrt (show 1≤n by linarith)
      have hSqrt : (5120000:ℝ)≤Real.sqrt n :=
        (Real.le_sqrt (by norm_num) hn0.le).2 (by norm_num at hn ⊢; linarith)
      have hRoot := mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg n)
      rw [← pow_two, Real.sq_sqrt hn0.le] at hRoot
      have hLP := mul_le_mul_of_nonneg_right hLn hLog0
      have hLN := mul_le_mul_of_nonneg_left (show Real.log n≤1+Real.log n by linarith)
        (show 0≤1+Real.log n by linarith)
      nlinarith
    have he : (1:ℝ)/20000*n/(2*L)=2*((1:ℝ)/20000*n/(4*L)) := by ring_nf
    rw [he] at h₂
    linarith

/-- For `n ≥ 10^32`, `k, L ≤ n`, `L ≤ 160000 k` and `k log n, t log n ≤ n / 10^19`, the sum over
the support sizes `1 ≤ s ≤ L` in `innerRegion_explicit_bound`, with `B = B(s)`, is at most
`1/100`: each term is at most `n⁻⁴`, and there are at most `n` terms. -/
theorem inner_bound_small_height {n k t L : ℕ}
    (hn : 10^32≤n) (hkn : k≤n) (hLn : L≤n) (hCap : L≤160000*k)
    (hK : (k:ℝ)*Real.log (n:ℝ)≤(n:ℝ)/10^19)
    (hT : (t:ℝ)*Real.log (n:ℝ)≤(n:ℝ)/10^19) :
    (∑ s ∈ Finset.Icc 1 L, (n.choose s:ℝ)*(2:ℝ)^s*
      Real.exp (2*(k:ℝ)*(s:ℝ)/(n:ℝ)-
        ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*innerNormBound n t s)))≤(1:ℝ)/100 := by
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnReal : (10:ℝ)^32≤(n:ℝ) := by exact_mod_cast hn
  have hℓ := log_ge_one_of_large (show 3≤n by omega)
  have hT' := max_height_bound hn hT
  have hOne (s : ℕ) (hS : s∈Finset.Icc 1 L) :
      (n.choose s:ℝ)*(2:ℝ)^s*
        Real.exp (2*(k:ℝ)*(s:ℝ)/(n:ℝ)-
          ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*innerNormBound n t s))
        ≤ ((n:ℝ)^4)⁻¹ := by
    obtain ⟨hs, hSL⟩ := Finset.mem_Icc.mp hS
    have hsn := hSL.trans hLn
    have hs' : (1:ℝ)≤(s:ℝ) := by exact_mod_cast hs
    have hsr : 0<(s:ℝ) := by linarith
    have hsn' : (s:ℝ)≤(n:ℝ) := by exact_mod_cast hsn
    have hsk : (s:ℝ)≤160000*(k:ℝ) := by exact_mod_cast hSL.trans hCap
    let q := 1+Real.log ((n:ℝ)/(s:ℝ))
    let H : ℝ := ((max t 10:ℕ):ℝ)
    have hq : 1≤q := by
      unfold q
      linarith [Real.log_nonneg ((le_div_iff₀ hsr).2 (by linarith : 1*(s:ℝ)≤(n:ℝ)))]
    have hH : 0<H := by
      change (0:ℝ) < ((max t 10:ℕ):ℝ)
      exact_mod_cast (show 0<max t 10 by omega)
    have hM : 0<H+(s:ℝ)*q :=
      add_pos_of_pos_of_nonneg hH (mul_nonneg hsr.le (by linarith))
    have hCh := log_choose_le_entropy hs hsn
    have hChp : 0<(n.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hsn
    have hChoose : (n.choose s:ℝ)≤Real.exp ((s:ℝ)*q) := by
      rw [← Real.exp_log hChp]
      exact Real.exp_le_exp.mpr hCh
    have hTwo : (2:ℝ)^s≤Real.exp ((s:ℝ)*q) := by
      have hE : 2≤Real.exp q := by
        have hh := Real.exp_le_exp.mpr hq
        linarith [Real.exp_one_gt_d9]
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) hE s
    have hKs : 2*(k:ℝ)*(s:ℝ)/(n:ℝ)≤2*(s:ℝ)*q := by
      apply (div_le_iff₀ hn').2
      have hKn : (k:ℝ)≤(n:ℝ) := by exact_mod_cast hkn
      have he := mul_le_mul_of_nonneg_right hKn hsr.le
      have he' := mul_le_mul_of_nonneg_left hq
        (show 0≤(s:ℝ)*(n:ℝ) by positivity)
      nlinarith
    have ha : (1:ℝ)/20000≤(Real.pi/4)^2/10000 := by
      nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos (sub_pos.mpr Real.pi_gt_three)]
    have hMain : (1:ℝ)/20000*(n:ℝ)*(s:ℝ)/(H+(s:ℝ)*q) ≤
        ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*innerNormBound n t s) := by
      rw [innerNormBound]
      change _≤_/ (4*(2500*(H+(s:ℝ)*q)))
      calc
        _ ≤ ((Real.pi/4)^2/10000*(n:ℝ)*(s:ℝ))/(H+(s:ℝ)*q) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hn'.le) hsr.le) hM.le
        _ = _ := by
          rw [show 4*(2500*(H+(s:ℝ)*q))=10000*(H+(s:ℝ)*q) by ring, ← div_div]
          congr 1
          ring
    have hExp := log_count_exponent_le hnReal hs' hsn' hsk (by positivity) hH hℓ hK hT'
    change 4*(s:ℝ)*q-(1:ℝ)/20000*(n:ℝ)*(s:ℝ)/(H+(s:ℝ)*q) ≤ -4*Real.log (n:ℝ) at hExp
    calc
      _ ≤ Real.exp ((s:ℝ)*q)*Real.exp ((s:ℝ)*q)*
          Real.exp (2*(k:ℝ)*(s:ℝ)/(n:ℝ)-
            ((n:ℝ)*(Real.pi/4)^2*(s:ℝ))/(4*innerNormBound n t s)) := by
        gcongr
      _ ≤ Real.exp (-4*Real.log (n:ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [show -4*Real.log (n:ℝ)=-((4:ℕ)*Real.log (n:ℝ)) by ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn']
  have hN : ((Finset.Icc 1 L).card:ℝ)≤(n:ℝ) := by
    exact_mod_cast ((Finset.card_le_card (Finset.Icc_subset_Icc_right hLn)).trans (by simp))
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 L, ((n:ℝ)^4)⁻¹ := Finset.sum_le_sum hOne
    _ ≤ (n:ℝ)*((n:ℝ)^4)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity : 0<(n:ℝ)^4)).2
      have hn5 : (5:ℝ)≤(n:ℝ) := by linarith
      have hP := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) hn5 3
      nlinarith [mul_le_mul_of_nonneg_right hP hn'.le]

end HadamardCount.PartialHadamard
