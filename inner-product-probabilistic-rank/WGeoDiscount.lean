module

public import WGeoSample

import OAITensorPriceBasic
import OAITensorPriceWidth
import WGeoGate
import WGeoMove
import WGeoRank
import WGeoRays

/-! # From a large Walsh coefficient to a saving at each crossing -/

public section
noncomputable section

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

private theorem origin_le_mass2 {A : Type} [Zero A] [Fintype A] (M : PhaseMat A) :
    ‖M 0 0‖ ^ 2 ≤ mass2 M := by
  unfold mass2
  calc
    ‖M 0 0‖ ^ 2 ≤ ∑ y, ‖M 0 y‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖M 0 y‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : A))
    _ ≤ ∑ x, ∑ y, ‖M x y‖ ^ 2 :=
      Finset.single_le_sum (f := fun x : A => ∑ y, ‖M x y‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (0 : A))

private def originMat {A : Type} [Zero A] : PhaseMat A :=
  fun x y => if x = 0 ∧ y = 0 then 1 else 0

private theorem mass2_originMat (A : Type) [Zero A] [Fintype A] :
    mass2 (originMat : PhaseMat A) = 1 := by
  simp only [mass2, originMat, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), ite_and]
  simp

private theorem mass2_add_le {A : Type} [Fintype A] (M N : PhaseMat A) :
    mass2 (M + N) ≤ 2 * (mass2 M + mass2 N) := by
  unfold mass2
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  simp only [Pi.add_apply]
  calc
    ‖M x y + N x y‖ ^ 2 ≤ (‖M x y‖ + ‖N x y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖M x y‖ - ‖N x y‖)]

-- Rounding the sample count costs at most one additional bit.
private theorem sample_count (L t a : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (ht : L + 2*a < t) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ k : ℕ, 0 < k ∧ bits (Fin k) ≤ t*m ∧
      ((2 : ℝ)^L)^m / k ≤ (2 : ℝ)^(-2*a*m) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (t - (L + 2*a)))
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have hgap : 1 ≤ (m : ℝ) * (t - (L + 2*a)) :=
    (div_le_iff₀ (sub_pos.mpr ht)).mp (hn.trans (by exact_mod_cast hm))
  let r := (2 : ℝ)^((L + 2*a)*m)
  let k := ⌈r⌉₊
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 < k := Nat.ceil_pos.mpr hr
  have hrOne : 1 ≤ r := Real.one_le_rpow (by norm_num) (by positivity)
  have hkLower : r ≤ (k : ℝ) := Nat.le_ceil r
  have hkUpper : (k : ℝ) ≤ (2 : ℝ)^((L + 2*a)*m + 1) := by
    rw [Real.rpow_add_one two_ne_zero]
    exact (Nat.ceil_lt_add_one hr.le).le.trans (by linarith only [hrOne])
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  refine ⟨k, hk, (bits_le_iff (Fin k) _).mpr ?_, ?_⟩
  · rw [Fintype.card_fin]
    exact hkUpper.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith only [hgap]))
  · rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ)^(L*m) / r :=
        div_le_div_of_nonneg_left (by positivity) hr hkLower
      _ = _ := by
        dsimp only [r]
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring

private theorem tp_crossed_coeff {A : Type} [AddCommGroup A] [Fintype A]
    (b : Walsh A) (Y : PhaseMat A) (σ : Pair A) (s : ℝ) (p q d : Plane) (P : ℝ)
    (hY : TP (rectangle s A) (charged Y) P) :
    TP (tile p q d A) (crossed b (coeff b Y) σ) (P + fee s p q d * bits A) := by
  have hfirst := tp_first Y s p q d P hY
  have hsecond := tp_second b Y σ p q d (bot s) (bot (-s)) mid _ hfirst
  convert hsecond using 1
  simp only [fee, sidePay, extension]
  ring

private theorem exists_tile_width (p q d : Plane) :
    ∃ w, ∀ B : Type, Width (tile p q d B).supp w := by
  let sites : Set Plane := {p, -p, q, -q, d, -d}
  have hsites : sites.Finite :=
    (((((Set.finite_singleton (-d)).insert d).insert (-q)).insert q).insert (-p)).insert p
  obtain ⟨w, hw⟩ := exists_width hsites
  refine ⟨w, fun B => hw.subset ?_⟩
  intro z hz
  by_contra hout
  change z ∉ ({p, -p, q, -q, d, -d} : Set Plane) at hout
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hout
  rcases hout with ⟨hp, hp', hq, hq', hd, hd'⟩
  obtain ⟨x, y, hxy⟩ := hz
  exact hxy (by simp [tile, lines, hp, hp', hq, hq', hd, hd'])

private theorem bits_tile (B : Type) [Finite B] [Nonempty B] :
    bits (Tile B) = 12 * bits B := by
  simp only [Tile, Gate, Pair, bits_prod]
  ring

/-- If the origin accounts for more than the stated share of the coefficient energy,
the main term has a uniform price discount. The remainder costs up to `C * m` more
and has exponentially small squared coefficient mass. -/
theorem discounted_crossings {A : Type} [AddCommGroup A] [Fintype A]
    (b : Walsh A) (X : PhaseMat A) (s P : ℝ) (hs : 0 < s) (hbits : 0 < bits A)
    (hX : TP (rectangle s A) (charged X) P)
    (hbig : (2:ℝ)^((P - (3 + Real.sqrt (1+s^2))*bits A)/(1+s)) <
      ‖coeff b X 0 0‖^2 / mass2 (coeff b X)) :
    ∃ (p q d : Plane) (g a C : ℝ), p ≠ 0 ∧ q ≠ 0 ∧ d ≠ 0 ∧ p+q=d ∧ 0 < g ∧ 0 < a ∧ 0 < C ∧
      ∀ᶠ m : ℕ in Filter.atTop, ∃ f : Bool → PhaseMat (Fin m → A),
        (∀ x y, f false x y + f true x y = if x = 0 ∧ y = 0 then 1 else 0) ∧
        mass2 (f false) ≤ 4 ∧ mass2 (f true) ≤ (2:ℝ)^(-2*a*m) ∧
        (∀ σ, TP (tile p q d (Fin m → A)) (crossed (b.repeat m) (f false) σ)
          ((wt p q d * bits A - g) * m)) ∧
        (∀ σ, TP (tile p q d (Fin m → A)) (crossed (b.repeat m) (f true) σ)
          ((wt p q d * bits A - g + C) * m)) := by
  let K := (3 + Real.sqrt (1+s^2)) * bits A
  let L := Real.logb 2 (mass2 (coeff b X) / ‖coeff b X 0 0‖^2)
  have hratio : 0 < ‖coeff b X 0 0‖^2 / mass2 (coeff b X) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans hbig
  have hcoeff : coeff b X 0 0 ≠ 0 := by
    intro hz
    simp [hz] at hratio
  have horigin : 0 < ‖coeff b X 0 0‖^2 := pow_pos (norm_pos_iff.mpr hcoeff) 2
  have hterm := origin_le_mass2 (coeff b X)
  have hmass := horigin.trans_le hterm
  have hL : 0 ≤ L :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ horigin).mpr (by simpa using hterm))
  have hLpow : (2 : ℝ)^L = mass2 (coeff b X) / ‖coeff b X 0 0‖^2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos hmass horigin)
  have hnegL : (2 : ℝ)^(-L) = ‖coeff b X 0 0‖^2 / mass2 (coeff b X) := by
    rw [Real.rpow_neg (by norm_num), hLpow, inv_div]
  have hsOne : 0 < 1+s := by positivity
  change (2 : ℝ)^((P - K)/(1+s)) < _ at hbig
  rw [← hnegL, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at hbig
  have hupper : L < (K - P) / (1+s) := by
    apply (lt_div_iff₀ hsOne).mpr
    have h := (div_lt_iff₀ hsOne).mp hbig
    linarith only [h]
  obtain ⟨t, hLt, htK⟩ := exists_between hupper
  let a := (t - L) / 4
  have ha : 0 < a := div_pos (sub_pos.mpr hLt) (by norm_num)
  have hta : L + 2*a < t := by dsimp only [a]; linarith only [hLt]
  let g := (K - (P + (1+s)*t)) / 2
  have hg : 0 < g := by
    have ht := (lt_div_iff₀ hsOne).mp htK
    dsimp only [g]
    linarith only [ht]
  let ε := g / bits A
  obtain ⟨R, hR, hrays⟩ := choose_rays s ε hs (div_pos hg hbits)
  let p := leftRay s R
  let q := leftRay (-s) R
  let d := auxRay R
  have hprice : P + (1+s)*t + fee s p q d * bits A ≤ wt p q d * bits A - g := by
    change (1 + Real.sqrt (1+s^2) + 2) + fee s p q d ≤ wt p q d + ε at hrays
    have hscale := mul_le_mul_of_nonneg_right hrays hbits.le
    have hε : ε * bits A = g := div_mul_cancel₀ _ hbits.ne'
    dsimp only [g, K] at hscale hε ⊢
    linarith only [hscale, hε]
  obtain ⟨w, hw⟩ := exists_tile_width p q d
  let C := 1 + max 0 (12*w*bits A - (wt p q d * bits A - g))
  have hC : 0 < C := by
    dsimp only [C]
    linarith only [le_max_left (0 : ℝ) (12*w*bits A - (wt p q d * bits A - g))]
  have hformat : 12*w*bits A ≤ wt p q d * bits A - g + C := by
    dsimp only [C]
    linarith only [le_max_right (0 : ℝ) (12*w*bits A - (wt p q d * bits A - g))]
  refine ⟨p, q, d, g, a, C, leftRay_ne_zero s R hR, leftRay_ne_zero (-s) R hR,
    auxRay_ne_zero R hR, leftRay_add s R, hg, ha, hC, ?_⟩
  filter_upwards [sample_count L t a hL ha hta] with m hm
  obtain ⟨k, hk, hkb, hkerr⟩ := hm
  obtain ⟨Y, hY, hYerr⟩ := tp_sample b X s P m k hk (width_rectangle s hs _) hX hcoeff
  let M := coeff (b.repeat m) Y
  let E := originMat - M
  have hδ : (originMat : PhaseMat (Fin m → A)) =
      (fun x y => if x = 0 ∧ y = 0 then 1 else 0) := by
    funext x y
    by_cases h : x = 0 ∧ y = 0 <;> simp [originMat, h]
  rw [← hδ] at hYerr
  have hE : mass2 E ≤ (2 : ℝ)^(-2*a*m) := by
    rw [hLpow] at hkerr
    have herr : E = -(M - originMat) := (neg_sub M originMat).symm
    rw [herr]
    simpa only [mass2, Pi.neg_apply, norm_neg, M] using hYerr.trans hkerr
  have hM : mass2 M ≤ 4 := by
    have hEone : mass2 E ≤ 1 :=
      hE.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        rw [neg_mul, neg_mul]
        exact neg_nonpos.mpr (by positivity)))
    have hsum : M + E = originMat := by dsimp only [E]; abel
    have hsplit : M = originMat + (-E) := by rw [← hsum]; abel
    have hbound := mass2_add_le (originMat : PhaseMat (Fin m → A)) (-E)
    rw [← hsplit, mass2_originMat] at hbound
    have hneg : mass2 (-E) = mass2 E := by simp only [mass2, Pi.neg_apply, norm_neg]
    rw [hneg] at hbound
    linarith only [hbound, hEone]
  refine ⟨(fun | false => M | true => E), ?_, hM, hE, ?_, ?_⟩
  · intro x y
    change M x y + E x y = _
    calc
      _ = originMat x y := by simp only [E, Pi.sub_apply]; abel
      _ = _ := congrFun (congrFun hδ x) y
  · intro σ
    refine (tp_crossed_coeff (b.repeat m) Y σ s p q d _ hY).mono ?_
    rw [bits_fun, Nat.card_fin]
    calc
      _ ≤ P*m + (1+s)*(t*m) + fee s p q d * ((m : ℝ) * bits A) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkb hsOne.le)) le_rfl
      _ = (P + (1+s)*t + fee s p q d * bits A) * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprice (Nat.cast_nonneg m)
  · intro σ
    refine (tp_format (hw (Fin m → A)) (crossed (b.repeat m) E σ)).mono ?_
    rw [bits_tile, bits_fun, Nat.card_fin]
    calc
      _ = (12*w*bits A)*m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hformat (Nat.cast_nonneg m)

end WalshRank.Bridge
