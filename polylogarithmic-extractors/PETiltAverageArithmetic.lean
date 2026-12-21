module

public import PETiltAveragePrice

public section
noncomputable section

/-! # Turning near equality in the square bound into a polynomial estimate -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem target_scale (hL : 0 ≤ L) (hv : 0 ≤ v) :
    √(L*v)*√v = √L*v := by
  rw [sqrt_mul hL,mul_assoc,mul_self_sqrt hv]

theorem target_gap (ha : 0 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v) (r : ℝ) :
    (|a + √a*r - a| - σ)^2 = a*(v+r^2-2*√v*|r|) := by
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sqrt_nonneg _),hσ,← mul_sub,
    mul_pow,sq_sqrt ha]
  congr 1
  rw [sub_sq,sq_abs,sq_sqrt hv]
  ring

theorem root_price (ha : 0 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    ξ*b*poly a σ (a+√a*r) ≤
      a*(v+r^2-2*√v*|r|) + |(i:ℝ)-(a+√a*r)| := by
  have hs : 0 ≤ σ := hσ.symm ▸ mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [← target_gap ha hv hσ r,abs_sub_comm (i:ℝ)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,hb,mul_one,abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left (abs_poly_le a σ _ i hs) hx).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hp

theorem scaled_poly (ha : 0 < a) (σ r : ℝ) :
    poly a σ (a+√a*r) = a*(r^2 + linear a σ*(√a*r)/a + free a σ/a) := by
  rw [poly_expand,add_sub_cancel_left,mul_pow,sq_sqrt ha.le,mul_add a,mul_add a,
    mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
  rfl

end PolylogExtractors.Tilt

end

/-! ## A pointwise saving on rows of moderate mass -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem rounded_bound (ha : 1/4 ≤ a) (hv : 0 ≤ v) (hσ : σ = √a * √v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+2*σ)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    2*√v*|r| ≤ v+r^2 - ξ*b*(r^2 + linear a σ*(√a*r)/a + free a σ/a) +
      4*|(i:ℝ)-(a+√a*r)| := by
  have h : 0 < a := by linarith
  have H := root_price h.le hv hσ hx hp hb r i
  rw [scaled_poly h] at H
  have H' := mul_le_mul_of_nonneg_right ha (abs_nonneg ((i:ℝ)-(a+√a*r)))
  apply le_of_mul_le_mul_left _ h
  linarith only [H,H']

theorem outside (hv : 0 ≤ v) (r : ℝ) :
    2*√v*|r| ≤ low v*v+high v*r^2 := by
  have e := sq_sqrt hv
  have h := sq_abs r
  unfold low high
  split
  · linarith only [e,h,sq_nonneg (4*√v-3*|r|)]
  · linarith only [e,h,sq_nonneg (√v-|r|)]

theorem all_rows (hL : 1/2 ≤ L) (hv : 0 ≤ v) (hσ : σ = √(L*v)*√v)
    (hx : 0 ≤ ξ) (hp : ξ*(64*(1+4*√L)) ≤ 1) (hb : |b| = 1) (r : ℝ) (i : ℤ) :
    2*√v*|r| ≤ low v*v + high v*r^2 -
      tilt ξ v*b*(r^2 + linear (L*v) σ*(√(L*v)*r)/(L*v) + free (L*v) σ/(L*v)) +
      4*|(i:ℝ)-(L*v+√(L*v)*r)| := by
  by_cases z : 1/2 ≤ v ∧ v ≤ 2
  · rw [tilt,ite_eq_left z,low,high,ite_eq_right (not_lt.mpr z.1),
      ite_eq_right (not_lt.mpr z.1),one_mul,one_mul]
    have ha : 1/4 ≤ L*v := by nlinarith [z.1]
    have hs : σ ≤ √L*2 := by
      rw [hσ,target_scale (by linarith) hv]
      exact mul_le_mul_of_nonneg_left z.2 (sqrt_nonneg _)
    exact rounded_bound ha hv hσ hx
      ((mul_le_mul_of_nonneg_left (by linarith only [hs]) hx).trans hp) hb r i
  · rw [tilt,ite_eq_right z,zero_mul,zero_mul,sub_zero]
    exact (outside hv r).trans (le_add_of_nonneg_right (by positivity))

end PolylogExtractors.Tilt

end

/-! ## A bounded first test and a uniform signed saving -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem correction_bound (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) :
    |correction ξ v (L*v) σ| ≤ 1 := by
  unfold correction
  by_cases h : 1/2 ≤ v ∧ v ≤ 2
  · have ha : 1/4 ≤ L*v := by nlinarith [h.1]
    rw [abs_div,abs_mul,abs_of_nonneg (tilt_limits hx hu).1,
      abs_of_nonneg (show 0 ≤ L*v by linarith),div_le_iff₀ (show 0 < L*v by linarith)]
    have H := mul_le_mul (tilt_limits (v := v) hx hu).2 (linear_bounds (L*v) σ).2
      (abs_nonneg _) (by norm_num)
    linarith
  · rw [tilt,ite_eq_right h,zero_mul,zero_div,abs_zero]
    exact zero_le_one

theorem slope_bound (hb : |b| = 1) (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) : |slope ξ τ v (L*v) σ b| ≤ 2 := by
  have hs := correction_bound (v := v) (σ := σ) hL hx hu
  obtain ⟨h₁,h₂⟩ := test_bounds (v := v) hb hx hu
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,hb,mul_one,mul_one,abs_of_nonneg h₁,
    abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

theorem baseline_le (hv : 0 ≤ v) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) (a σ : ℝ) :
    low v*v + high v - tilt ξ v*τ*(1 + linear a σ) ≤ baseline ξ τ v := by
  have h : 0 ≤ ξ*τ := mul_nonneg hx ht
  have h' : ξ*τ ≤ (1/64)*(1/4) := mul_le_mul hu ht' ht (by norm_num)
  unfold low high tilt baseline
  rcases lt_or_ge v (1/2) with hv'|hv'
  · rw [ite_eq_left hv',ite_eq_left hv',ite_eq_right (fun z => (not_le.mpr hv') z.1)]
    nlinarith [mul_nonneg h hv]
  rw [ite_eq_right (not_lt.mpr hv'),ite_eq_right (not_lt.mpr hv')]
  rcases le_or_gt v 2 with hs|hs
  · rw [ite_eq_left ⟨hv',hs⟩]
    have hh := mul_le_mul_of_nonneg_left (linear_bounds a σ).1 h
    nlinarith [mul_nonneg h hv]
  · rw [ite_eq_right (fun z => (not_le.mpr hs) z.2)]
    nlinarith [mul_le_mul_of_nonneg_left hs.le h]

end PolylogExtractors.Tilt

end

/-! ## Separating the signed first and second moment tests -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem marked_square (ha : 0 ≤ a) (hb : |b| = 1) (U τ : ℝ) :
    (U+τ*b*√a)^2 = U^2 + 2*τ*b*√a*U + τ^2*a := by
  have h : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  rw [add_sq,mul_pow,mul_pow,sq_sqrt ha,h]
  ring

theorem marked_right (ha : 0 ≤ a) (U τ b : ℝ) :
    a+√a*(U+τ*b*√a) = (1+τ*b)*a+√a*U := by
  rw [mul_add,mul_left_comm (√a) (τ*b),mul_self_sqrt ha]
  ring

theorem marked_first (ha : 0 ≤ a) (ht : a = 0 → tilt ξ v = 0) (hb : |b| = 1)
    (U τ z : ℝ) :
    tilt ξ v*b*(z*(√a*(U+τ*b*√a))/a) =
    tilt ξ v*z/a*b*√a*U + tilt ξ v*τ*z := by
  by_cases h : a = 0
  · simp only [ht h,zero_mul,zero_div,add_zero]
  have hb' : b^2 = 1 := by rw [← sq_abs,hb,one_pow]
  rw [mul_add (√a),mul_left_comm (√a) (τ*b),mul_self_sqrt ha,mul_add z,
    ← mul_assoc z (τ*b),add_div,mul_div_cancel_right₀ _ h,mul_add]
  have h₁ : tilt ξ v*b*(z*(τ*b)) = tilt ξ v*τ*z := by
    rw [show tilt ξ v*b*(z*(τ*b)) = tilt ξ v*τ*z*b^2 by ring,hb',mul_one]
  rw [h₁]
  ring

theorem decompose (ha : 0 ≤ a) (ht : a = 0 → tilt ξ v = 0) (hb : |b| = 1)
    (σ τ U : ℝ) :
    let r := U+τ*b*√a
    low v*v + high v*r^2 - tilt ξ v*b*(r^2 + linear a σ*(√a*r)/a + free a σ/a) =
    (low v*v+high v - tilt ξ v*τ*(1+linear a σ)) + signed ξ τ v a σ*b +
      test ξ v b*(U^2-(1+τ*b)) + slope ξ τ v a σ b*√a*U + test ξ v b*τ^2*a := by
  dsimp only
  rw [mul_add (tilt ξ v*b),mul_add (tilt ξ v*b),marked_first ha ht hb,marked_square ha hb]
  unfold signed slope test correction
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with h|h <;>
    rw [h] <;> ring

end PolylogExtractors.Tilt

end

/-! ## Pointwise quadratic certificate for the last output bit -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

theorem marked_left (hL : 0 < L) (hv : 0 ≤ v) (U τ b : ℝ) :
    2*√v*|U+τ*b*√(L*v)| = 2*√L*|√(L*v)*U/L+τ*b*v| := by
  have e : √v*(U+τ*b*√(L*v)) = √L*(√(L*v)*U/L+τ*b*v) := by
    have e₁ : √L * (√(L*v)*U / L) = √v*U := by
      rw [← mul_div_assoc,← mul_assoc,sqrt_mul hL.le,← mul_assoc,
        mul_self_sqrt hL.le,mul_assoc,mul_div_cancel_left₀ _ hL.ne']
    rw [mul_add,mul_add (√L),e₁,mul_left_comm (√v),mul_comm (√v) (√(L*v)),
      target_scale hL.le hv,mul_left_comm (√L) (τ*b)]
  have e' := congrArg abs e
  rw [abs_mul,abs_mul (√L),abs_of_nonneg (sqrt_nonneg v),abs_of_nonneg (sqrt_nonneg L)] at e'
  rw [mul_assoc,mul_assoc 2 (√L),e']

theorem point (hL : 1/2 ≤ L) (hv : 0 ≤ v)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64) (ht : 0 ≤ τ) (ht' : τ ≤ 1/4)
    (hp : ξ*(64*(1+4*√L)) ≤ 1) (hb : |b| = 1) (U : ℝ) (i : ℤ) :
    let a := L*v
    let σ := √L*v
    2*√L*|√a*U/L+τ*b*v| ≤ baseline ξ τ v + signed ξ τ v a σ*b +
        test ξ v b*(U^2-(1+τ*b)) + slope ξ τ v a σ b*√a*U + 2*τ^2*L*v +
        4*|(i:ℝ)-((1+τ*b)*a+√a*U)| := by
  have h₀ : 0 < L := by linarith
  have ha := mul_nonneg h₀.le hv
  have hzero (z : L*v = 0) : tilt ξ v = 0 := by
    have hw := (mul_eq_zero.mp z).resolve_left h₀.ne'
    rw [hw,tilt,ite_eq_right (by norm_num)]
  have h := all_rows hL hv (target_scale h₀.le hv).symm hx hp hb (U+τ*b*√(L*v)) i
  rw [marked_left h₀ hv,decompose ha hzero hb,marked_right ha] at h
  dsimp only at h ⊢
  refine h.trans (add_le_add_left ?_ _)
  refine add_le_add ?_ ?_
  · gcongr
    exact baseline_le hv hx hu ht ht' _ _
  · rw [mul_assoc _ L v]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (test_bounds hb hx hu).2 (sq_nonneg _)) ha

end PolylogExtractors.Tilt

end

/-! ## Using the two moment inequalities at twice their test radius -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}
variable {Y S C : Type} [Fintype Y] [Fintype S] [Fintype C] {δ : ℝ}

theorem first_test {V : Y → ℝ} {U : Y × S × C → ℝ}
    (h : ∀ Q : Y → S → ℝ, (∀ y s, |Q y s| ≤ 1) →
      |avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.1 * U z)| ≤ δ)
    (Q : Y → S → ℝ) (hq : ∀ y s, |Q y s| ≤ 2) :
    avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.1 * U z) ≤ 2*δ := by
  have ht (y : Y) (s : S) : |Q y s/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hq y s]
  have he := (abs_le.mp (h (fun y s => Q y s / 2) ht)).2
  simp only [div_mul_eq_mul_div,Avg.div] at he
  linarith only [he]

theorem second_test {U : Y × S × C → ℝ} {V : S → ℝ}
    (h : ∀ Q : Y → S → ℝ, (∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 1) →
      avg (fun z : Y × S × C => Q z.1 z.2.1 * U z ^ 2) ≤
      avg (fun z : Y × S × C => Q z.1 z.2.1 * V z.2.1) + δ)
    (Q : Y → S → ℝ) (hq : ∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 2) :
    avg (fun z : Y × S × C => Q z.1 z.2.1 * (U z ^ 2 - V z.2.1)) ≤ 2*δ := by
  have ht (y : Y) (s : S) : 0 ≤ Q y s/2 ∧ Q y s/2 ≤ 1 :=
    ⟨div_nonneg (hq y s).1 (by norm_num),by linarith only [(hq y s).2]⟩
  have he := h (fun y s => Q y s/2) ht
  simp only [div_mul_eq_mul_div,Avg.div] at he
  simp only [mul_sub,Avg.sub]
  linarith only [he]

variable [Nonempty Y] [Nonempty S] [Nonempty C]
omit [Nonempty S] in
theorem signed_avg {mark : S → ℝ} (hm : avg mark = 0) (f : Y → ℝ) :
    avg (fun z : Y × S × C => f z.1 * mark z.2.1) = 0 := by
  rw [Avg.product]
  simp only [Avg.product (X := S) (Y := C),Avg.const,Avg.cmul,hm,mul_zero]

theorem base_avg {V : Y → ℝ} (hm : avg V = 1) (ξ τ : ℝ) :
    avg (fun z : Y × S × C => baseline ξ τ (V z.1)) = 2-ξ*τ/4 := by
  rw [Avg.product]
  simp only [Avg.const,baseline,Avg.sub,Avg.cmul,Avg.div,Avg.add,hm]
  ring

end PolylogExtractors.Tilt

end

/-! ## Averaging the pointwise certificate with explicit error costs -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}
variable {Y S C : Type} [Fintype Y] [Fintype S] [Fintype C] {δ : ℝ}
variable [Nonempty Y] [Nonempty S] [Nonempty C]

theorem saving (hL : 1/2 ≤ L) (hx : 0 ≤ ξ) (hu : ξ ≤ 1/64)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/4) (hp : ξ*(64*(1+4*√L)) ≤ 1)
    {V : Y → ℝ} {mark : S → ℝ} {U : Y × S × C → ℝ} {Z : Y × S × C → ℤ}
    (hv : ∀ y, 0 ≤ V y) (hm : avg V = 1)
    (hb : ∀ s, |mark s| = 1) (hz : avg mark = 0)
    (hone : ∀ Q : Y → S → ℝ, (∀ y s, |Q y s| ≤ 1) →
      |avg (fun z : Y × S × C => Q z.1 z.2.1 * √(L*V z.1) * U z)| ≤ δ)
    (htwo : ∀ Q : Y → S → ℝ, (∀ y s, 0 ≤ Q y s ∧ Q y s ≤ 1) →
      avg (fun z : Y × S × C => Q z.1 z.2.1 * U z ^ 2) ≤
      avg (fun z : Y × S × C => Q z.1 z.2.1 * (1+τ*mark z.2.1)) + 100*δ)
    (hi : avg (fun z : Y × S × C => |(Z z : ℝ) -
      ((1+τ*mark z.2.1)*(L*V z.1)+√(L*V z.1)*U z)|) ≤ 100*L*δ) :
    2*√L * avg (fun z : Y × S × C =>
      |√(L*V z.1)*U z/L+τ*mark z.2.1*V z.1|) ≤
        2-ξ*τ/4 + 2*τ^2*L + (400*L+202)*δ := by
  have he := Avg.mono (fun z : Y × S × C =>
    point hL (hv z.1) hx hu ht ht' hp (hb z.2.1) (U z) (Z z))
  have h₁ := first_test (V := fun y => √(L*V y)) hone
    (fun y s => slope ξ τ (V y) (L*V y) (√L*V y) (mark s))
    (fun y s => slope_bound (hb s) hL hx hu ht ht')
  have h₂ := second_test (V := fun s => 1+τ*mark s) htwo
    (fun y s => test ξ (V y) (mark s)) (fun y s => test_bounds (hb s) hx hu)
  have h₃ := signed_avg (C := C) hz (fun y => signed ξ τ (V y) (L*V y) (√L*V y))
  have h₄ : avg (fun z : Y × S × C => V z.1) = 1 := by
    rw [Avg.product]
    simp only [Avg.const,hm]
  simp only [Avg.add,Avg.cmul,base_avg hm,h₃,h₄] at he
  linarith only [he,h₁,h₂,hi]

end PolylogExtractors.Tilt

end

/-! ## Absorbing the perturbation, integrality error and rounding in the signed saving -/

section

open Classical Finset

namespace PolylogExtractors.Tilt
open Real
variable {L v a σ U r τ ξ b : ℝ}

variable {x δ : ℝ}

theorem magnitude (hx : 4096 ≤ x) (hc : L ≤ x^2) :
    0 ≤ 1/x^3 ∧ 1/x^3 ≤ 1/64 ∧ 0 ≤ 1/x^10 ∧ 1/x^10 ≤ 1/4 ∧
    1/x^3 * (64*(1+4*√L)) ≤ 1 ∧ 1/x^100 ≤ 1/2 := by
  have h : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have hs : √L ≤ x := (sqrt_le_iff.mpr ⟨h₀.le,hc⟩)
  have big (d : ℕ) (hd : 1 ≤ d) : 4096 ≤ x^d :=
    hx.trans (le_self_pow₀ h (by omega))
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [big 3 (by decide)]),by positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith only [big 10 (by decide)]),
    ?_,one_div_le_one_div_of_le (by norm_num) (by linarith only [big 100 (by decide)])⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right (big 2 (by decide)) h₀.le,hx,hs]

theorem residue (hx : 4096 ≤ x) (hc : L ≤ x^2) :
    2*(1/x^10)^2*L + (400*L+202+400*√L+2)*(1/x^100) ≤ (1/x^3)*(1/x^10)/4 := by
  have h : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have h₁ : x ≤ x^2 := le_self_pow₀ h (by decide)
  have h₂ : √L ≤ x := sqrt_le_iff.mpr ⟨h₀.le,hc⟩
  have h₃ : 1/x^100 ≤ (1/x^10)^2 := by
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide))
  have h₄ : 400*L+202+400*√L+2 ≤ 1004*x^2 := by linarith
  have hp : 4096 ≤ x^5 := hx.trans (le_self_pow₀ h (by decide))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul h₄ h₃ (by positivity) (by positivity))) ?_
  field_simp
  linarith

end PolylogExtractors.Tilt

end
