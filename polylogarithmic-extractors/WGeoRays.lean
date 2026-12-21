module

public import OAITensorPrice
public import WGeoBase

import WGeoRank

/-! # Euclidean ray bounds for the planar wiring costs -/

public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace

namespace WalshRank.Bridge

/-- Combined length added by joining a to d and b to −d. -/
@[expose]
def extension (a b d : Plane) : ℝ := dist d a + dist (-d) b

/-- Two triangle semiperimeters and the extension length on one side of the rectangle. -/
@[expose]
def sidePay (s : ℝ) (p q d : Plane) : ℝ :=
  perim3 (top s) (bot s) p + perim3 (bot s) (-q) mid +
    extension (top s) (bot s) d

/-- Both side costs plus extensions of the two middle wires. -/
@[expose]
def fee (s : ℝ) (p q d : Plane) : ℝ :=
  sidePay s p q d + sidePay (-s) q p d + 2 * extension cent 0 d

private theorem norm_smul_pos (u : Plane) {R : ℝ} (hR : 0 < R) :
    ‖R • u‖ = R * ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]

/-- For `R > 0` and nonzero `u`, the distance exceeds the linear projection estimate
by at most `‖x‖ ^ 2 / (2 * R * ‖u‖)`. -/
private theorem dist_smul_le (u x : Plane) {R : ℝ} (hR : 0 < R) (hu : 0 < ‖u‖) :
    dist (R • u) x ≤ R * ‖u‖ - ⟪u, x⟫_ℝ / ‖u‖ + ‖x‖ ^ 2 / (2 * (R * ‖u‖)) := by
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (R * ‖u‖) by positivity)
  calc
    _ ≤ ‖R • u - x‖ ^ 2 + (R * ‖u‖) ^ 2 := by
      nlinarith only [sq_nonneg (‖R • u - x‖ - R * ‖u‖)]
    _ = _ := by
      rw [norm_sub_sq_real, norm_smul_pos u hR, real_inner_smul_left]
      field_simp [hR.ne', hu.ne']
      ring

private theorem dist_smul_le_of_sq_le (u x : Plane) {R δ : ℝ}
    (hR : 0 < R) (hu : 0 < ‖u‖) (hx : ‖x‖ ^ 2 ≤ δ * (2 * (R * ‖u‖))) :
    dist (R • u) x ≤ R * ‖u‖ - ⟪u, x⟫_ℝ / ‖u‖ + δ :=
  (dist_smul_le u x hR hu).trans <|
    add_le_add_right ((div_le_iff₀ (by positivity)).2 hx) _

private theorem extension_smul_le (u x y : Plane) {R δ : ℝ}
    (hR : 0 < R) (hu : 0 < ‖u‖)
    (hx : ‖x‖ ^ 2 ≤ δ * (2 * (R * ‖u‖))) (hy : ‖y‖ ^ 2 ≤ δ * (2 * (R * ‖u‖))) :
    extension x y (R • u) ≤ 2 * R * ‖u‖ - ⟪u, x - y⟫_ℝ / ‖u‖ + 2 * δ := by
  have hleft := dist_smul_le_of_sq_le u x hR hu hx
  have hright := dist_smul_le_of_sq_le (-u) y hR
    (by simpa only [norm_neg] using hu) (by simpa only [norm_neg] using hy)
  rw [smul_neg, norm_neg, inner_neg_left, neg_div] at hright
  rw [extension, inner_sub_right, sub_div]
  linarith only [hleft, hright]

/-- A single ray length gives the projection bound for all pairs in the ball. -/
theorem exists_dist_add_neg_le (u : Plane) (hu : u ≠ 0) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ D : ℝ, 1 < D ∧ ∀ x y : Plane, ‖x‖ ≤ B → ‖y‖ ≤ B →
      dist (D • u) x + dist (-(D • u)) y ≤ 2 * D * ‖u‖ - ⟪u, x - y⟫_ℝ / ‖u‖ + ε := by
  have hnorm := norm_pos_iff.mpr hu
  let D := 2 + B ^ 2 / (ε * ‖u‖)
  have hD : 1 < D := by
    dsimp [D]
    linarith only [div_pos (pow_pos hB 2) (mul_pos hε hnorm)]
  have hbound : B ^ 2 ≤ (ε / 2) * (2 * (D * ‖u‖)) := by
    have hcancel := div_mul_cancel₀ (B ^ 2) (mul_pos hε hnorm).ne'
    dsimp [D]
    nlinarith only [hcancel, mul_nonneg hε.le hnorm.le]
  refine ⟨D, hD, fun x y hx hy => ?_⟩
  have hx' := (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans hbound
  have hy' := (pow_le_pow_left₀ (norm_nonneg y) hy 2).trans hbound
  have he := extension_smul_le u x y (zero_lt_one.trans hD) hnorm hx' hy'
  change extension x y (D • u) ≤ _
  linarith only [he]

private theorem norm_xy_sq (x y : ℝ) : ‖xy x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [xy]

private theorem inner_xy (a b x y : ℝ) : ⟪xy a b, xy x y⟫_ℝ = a * x + b * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [xy, RCLike.inner_apply, mul_comm]

private theorem leftRay_eq_smul (s R : ℝ) : leftRay s R = R • leftRay s 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [leftRay, xy, PiLp.smul_apply, mul_comm]

private theorem auxRay_eq_smul (R : ℝ) : auxRay R = R • auxRay 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [auxRay, xy, PiLp.smul_apply, mul_comm]

theorem leftRay_add (s R : ℝ) : leftRay s R + leftRay (-s) R = auxRay R := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [leftRay, auxRay, xy, PiLp.add_apply, two_mul]

theorem leftRay_ne_zero (s R : ℝ) (hR : 0 < R) : leftRay s R ≠ 0 := by
  intro h
  have hy := congrArg (fun z : Plane => z 1) h
  exact hR.ne' (by simpa [leftRay, xy] using hy)

theorem auxRay_ne_zero (R : ℝ) (hR : 0 < R) : auxRay R ≠ 0 := by
  intro h
  have hy := congrArg (fun z : Plane => z 1) h
  exact (mul_pos (show (0 : ℝ) < 2 by norm_num) hR).ne' (by simpa [auxRay, xy] using hy)

private theorem norm_xy (x y : ℝ) : ‖xy x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_xy_sq, Real.sq_sqrt (by positivity)]

private theorem norm_leftRay_one (s : ℝ) : ‖leftRay s 1‖ = Real.sqrt (1 + s ^ 2) := by
  simp [leftRay, norm_xy, add_comm]

private theorem norm_auxRay_one : ‖auxRay 1‖ = 2 := by
  simp [auxRay, norm_xy]

private theorem dist_mid_bot (s : ℝ) : dist mid (bot s) = Real.sqrt (1 + s ^ 2) / 2 := by
  have h : bot s - mid = leftRay s (1 / 2) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [bot, mid, leftRay, xy, PiLp.sub_apply, div_eq_mul_inv]
  rw [dist_comm mid, dist_eq_norm, h, leftRay_eq_smul, norm_smul_pos _ (by norm_num),
    norm_leftRay_one]
  ring

private theorem sq_le_ray_error {u x : Plane} {R δ B : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hu : 1 ≤ ‖u‖)
    (hx : ‖x‖ ^ 2 ≤ B) (hB : B ≤ δ * (2 * R)) :
    ‖x‖ ^ 2 ≤ δ * (2 * (R * ‖u‖)) := by
  calc
    _ ≤ B := hx
    _ ≤ δ * (2 * R) := hB
    _ ≤ _ := by
      rw [← mul_assoc 2 R _, ← mul_assoc δ (2 * R) _]
      exact le_mul_of_one_le_right (by positivity) hu

private theorem perim3_smul_le (u a b : Plane) {R δ : ℝ}
    (hR : 0 < R) (hu : 0 < ‖u‖)
    (ha : ‖a‖ ^ 2 ≤ δ * (2 * (R * ‖u‖))) (hb : ‖b‖ ^ 2 ≤ δ * (2 * (R * ‖u‖))) :
    perim3 a b (R • u) ≤ ‖R • u‖ + (dist a b - ⟪u, a + b⟫_ℝ / ‖u‖) / 2 + δ := by
  have hleft := dist_smul_le_of_sq_le u a hR hu ha
  have hright := dist_smul_le_of_sq_le u b hR hu hb
  simp only [perim3, dist_comm b (R • u), inner_add_right, add_div, norm_smul_pos u hR]
  linarith only [hleft, hright]

private theorem aux_extension_le {a b : Plane} {R δ : ℝ}
    (hR : 0 < R)
    (ha : ‖a‖ ^ 2 ≤ δ * (2 * (R * ‖auxRay 1‖)))
    (hb : ‖b‖ ^ 2 ≤ δ * (2 * (R * ‖auxRay 1‖)))
    (hheight : (a - b) 1 = 1) :
    extension a b (auxRay R) ≤ 2 * ‖auxRay R‖ - 1 + 2 * δ := by
  have hinner : ⟪auxRay 1, a - b⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [auxRay, xy, hheight, RCLike.inner_apply]
  have he := extension_smul_le (auxRay 1) a b hR (by rw [norm_auxRay_one]; norm_num) ha hb
  rw [hinner, norm_auxRay_one, (show (2 : ℝ) / 2 = 1 by norm_num), ← auxRay_eq_smul] at he
  have hnorm : ‖auxRay R‖ = R * 2 := by
    rw [auxRay_eq_smul, norm_smul_pos _ hR, norm_auxRay_one]
  rw [hnorm]
  linarith only [he]

private theorem sidePay_ray_le (s : ℝ) {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ) (hbound : 1 + s ^ 2 ≤ δ * (2 * R)) :
    sidePay s (leftRay s R) (leftRay (-s) R) (auxRay R) ≤
      ‖leftRay s R‖ + ‖leftRay (-s) R‖ + 2 * ‖auxRay R‖ -
        (1 + Real.sqrt (1 + s ^ 2)) / 2 + 4 * δ := by
  have hrad : 0 ≤ 1 + s ^ 2 := by positivity
  have hsqrt : 1 ≤ Real.sqrt (1 + s ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_nonneg s]
  have hleft : 1 ≤ ‖leftRay s 1‖ := by rwa [norm_leftRay_one]
  have hright : 1 ≤ ‖-leftRay (-s) 1‖ := by
    simpa only [norm_neg, norm_leftRay_one, neg_sq] using hsqrt
  have haxis : 1 ≤ ‖auxRay 1‖ := by rw [norm_auxRay_one]; norm_num
  have htop : ‖top s‖ ^ 2 ≤ 1 + s ^ 2 := by
    rw [top, norm_xy_sq]
    nlinarith only [sq_nonneg s]
  have hbot : ‖bot s‖ ^ 2 ≤ 1 + s ^ 2 := by
    rw [bot, norm_xy_sq]
    nlinarith only [sq_nonneg s]
  have hmid : ‖mid‖ ^ 2 ≤ 1 + s ^ 2 := by
    rw [mid, norm_xy_sq]
    nlinarith only [sq_nonneg s]
  have rayError (u x : Plane) (hu : 1 ≤ ‖u‖) (hx : ‖x‖ ^ 2 ≤ 1 + s ^ 2) :
      ‖x‖ ^ 2 ≤ δ * (2 * (R * ‖u‖)) :=
    sq_le_ray_error hR hδ hu hx hbound
  have hprojLeft : ⟪leftRay s 1, top s + bot s⟫_ℝ / ‖leftRay s 1‖ =
      Real.sqrt (1 + s ^ 2) := by
    rw [norm_leftRay_one, inner_add_right]
    apply (div_eq_iff (zero_lt_one.trans_le hsqrt).ne').2
    simp only [leftRay, top, bot, mul_one, inner_xy]
    nlinarith only [Real.sq_sqrt hrad]
  have hprojRight : ⟪-leftRay (-s) 1, mid + bot s⟫_ℝ / ‖-leftRay (-s) 1‖ =
      Real.sqrt (1 + s ^ 2) / 2 := by
    rw [norm_neg, norm_leftRay_one, neg_sq, inner_neg_left, inner_add_right]
    apply (div_eq_iff (zero_lt_one.trans_le hsqrt).ne').2
    simp only [leftRay, mid, bot, mul_one, inner_xy]
    nlinarith only [Real.sq_sqrt hrad]
  have hfirst := perim3_smul_le (leftRay s 1) (top s) (bot s) hR
    (zero_lt_one.trans_le hleft) (rayError _ _ hleft htop) (rayError _ _ hleft hbot)
  rw [hprojLeft, dist_top_bot, ← leftRay_eq_smul] at hfirst
  have hsecond := perim3_smul_le (-leftRay (-s) 1) mid (bot s) hR
    (zero_lt_one.trans_le hright) (rayError _ _ hright hmid) (rayError _ _ hright hbot)
  rw [hprojRight, dist_mid_bot, sub_self, zero_div, add_zero, smul_neg, ← leftRay_eq_smul,
    norm_neg] at hsecond
  have hcycle : perim3 (bot s) (-leftRay (-s) R) mid = perim3 mid (bot s) (-leftRay (-s) R) := by
    unfold perim3
    ring
  have hext := aux_extension_le hR (rayError _ _ haxis htop) (rayError _ _ haxis hbot)
    (show (top s - bot s) 1 = 1 by simp [top, bot, xy, PiLp.sub_apply])
  rw [sidePay, hcycle]
  linarith only [hfirst, hsecond, hext]

theorem choose_rays (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
    let p := leftRay s R
    let q := leftRay (-s) R
    let d := auxRay R
    (1 + Real.sqrt (1+s^2) + 2) + fee s p q d ≤ wt p q d + ε := by
  -- The four half-perimeters and eight extension distances each cost at most δ in error.
  let δ := ε / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let R := (1 + s ^ 2) / (2 * δ)
  have hR : 0 < R := by
    apply div_pos _ (by positivity)
    linarith only [pow_pos hs 2]
  have hbound : 1 + s ^ 2 ≤ δ * (2 * R) := by
    rw [show δ * (2 * R) = R * (2 * δ) by ring]
    exact (div_mul_cancel₀ _ (mul_pos zero_lt_two hδ).ne').symm.le
  have hleft := sidePay_ray_le s hR hδ.le hbound
  have hright := sidePay_ray_le (-s) hR hδ.le (by simpa only [neg_sq] using hbound)
  rw [neg_neg, neg_sq] at hright
  have hcent : ‖cent‖ ^ 2 ≤ 1 + s ^ 2 := by
    rw [cent, norm_xy_sq]
    nlinarith only [sq_nonneg s]
  have hzero : ‖(0 : Plane)‖ ^ 2 ≤ 1 + s ^ 2 := by
    rw [norm_zero]
    nlinarith only [sq_nonneg s]
  have haxis : 1 ≤ ‖auxRay 1‖ := by rw [norm_auxRay_one]; norm_num
  have hext := aux_extension_le hR
    (sq_le_ray_error hR hδ.le haxis hcent hbound)
    (sq_le_ray_error hR hδ.le haxis hzero hbound)
    (show (cent - 0) 1 = 1 by simp [cent, xy])
  refine ⟨R, hR, ?_⟩
  dsimp only
  rw [fee, wt]
  dsimp [δ] at hleft hright hext
  linarith only [hleft, hright, hext]

end WalshRank.Bridge
