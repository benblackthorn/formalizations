module

public import PEFiniteAttain

public section
noncomputable section

/-! # Monotonicity of the Poisson modal probability -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

/-- Poisson probability at the integer part of the mean. -/
@[expose] def peak (x : ℝ) := pois x ⌊x⌋₊

theorem peak_eq (hl : ↑j ≤ x) (hu : x ≤ ↑j+1) : peak x = pois x j := by
  have hx := (Nat.cast_nonneg _).trans hl
  rcases hx.eq_or_lt with hz | hz
  · have hj : j = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hl.trans hz.ge)
    simp [peak, ← hz, hj]
  exact mul_left_cancel₀ hz.ne' ((at_floor hx).symm.trans (piece hl hu))

theorem lower_peak (hj : (j:ℝ) ≤ x) (h : x < y) : pois y j < pois x j := by
  rcases ((Nat.cast_nonneg _).trans hj).eq_or_lt with hz | hx
  · have hj' : j = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hj.trans hz.ge)
    simp [pois, hj', ← hz, hz.trans_lt h]
  have hy := hx.trans h
  rw [← log_lt_log_iff (mass_pos hy _) (mass_pos hx _), log_mass hy, log_mass hx]
  have ht := log_lt_sub_one_of_pos (div_pos hy hx) ((one_lt_div hx).mpr h).ne'
  rw [log_div hy.ne' hx.ne', show y / x - 1 = (y - x)/x by rw [sub_div, div_self hx.ne'],
    lt_div_iff₀ hx] at ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr (log_le_log hx h.le))]

theorem drops (hx : 0 ≤ x) (h : x < y) : peak y < peak x := by
  apply lt_of_neg_lt_neg
  refine glue (f := fun v => -peak v) ?_ hx h
  intro j a ha b hb hab
  dsimp only
  rw [peak_eq ha.1 ha.2, peak_eq hb.1 hb.2]
  exact neg_lt_neg (lower_peak ha.1 hab)

theorem ratio (hx : 0 ≤ x) (h : x ≤ y) :
    x * loss y ≤ y * loss x := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have he := mul_le_mul_of_nonneg_left (drops hx h).le (mul_nonneg hx (hx.trans h.le))
  change x * y * pois y _ ≤ x * y * pois x _ at he
  rw [at_floor hx, at_floor (hx.trans h.le)]
  linarith only [he]

end PolylogExtractors.Bin

end

/-! ## Comparison of the two cell laws and their optimized deficits -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem compare_loss (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R) :
    (1 - x / R) * loss x ≤ binLoss R x ∧ binLoss R x ≤ loss x := by
  have h := loss_pos (by positivity : (0:ℝ) < R)
  rw [product hR hx hr, le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · have hl := ratio (sub_nonneg.mpr hr) (sub_le_self (R:ℝ) hx)
    have ha : (1 - x / R) * loss R ≤ loss (R-x) := by
      rw [show 1 - x / R = (R-x)/R by rw [sub_div, div_self (by positivity : (R:ℝ) ≠ 0)],
        div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (loss _)]
      exact hl
    rw [mul_comm _ (loss x), mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (loss_nn hx)
  exact mul_le_mul_of_nonneg_left ((ordered (sub_nonneg.mpr hr)
    (sub_le_self _ hx)).1) (loss_nn hx)

theorem sandwich {a : ℝ} (hJ : 0 < J) (ha : 0 < a) (hr : J * a ≤ R) :
    (1 - (a+1)/R) * psi J a ≤ phi R J a ∧ phi R J a ≤ psi J a := by
  have hR : 0 < R := by exact_mod_cast ((by positivity : (0:ℝ) < J*a).trans_le hr)
  obtain ⟨v,hv⟩ := exists_optimum hJ ha
  obtain ⟨z,hz,he⟩ := attain R J ha.le
  constructor
  · refine le_trans ?_ (le_phi hv.1 ha.le)
    rw [← hv.2, objective, ← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    have hl := near_mean ((optimum_iff hJ ha).mp hv) i
    exact le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hl (by positivity)) _)
        (loss_nn (hv.1.1 i))) (compare_loss hR (hv.1.1 i) (bounded hv.1 hr i)).1
  refine he.le.trans (le_trans ?_ (le_psi hJ ha hz.1))
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    (compare_loss hR (hz.1.1 i) (bounded hz.1 hr i)).2) (by positivity)

end PolylogExtractors.Bin

end

/-! ## A uniform error bound when the finite profile is replaced by its limit -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem psi_half (hJ : 0 < J) (hx : 0 < x) : psi J x ≤ 1 / (2 * √x) := by
  refine (psi_bound hJ hx).trans (one_div_le_one_div_of_le (by positivity) ?_)
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hx.le]
  nlinarith [mul_nonneg hx.le (show 0 ≤ exp 1-2 by linarith [exp_one_gt_d9])]

theorem gap {q H : ℕ} (hJ : 0 < J) (hx : 1 ≤ x) (hr : J*x ≤ R)
    (hs : 2^q * x ≤ R) (hh : H ≤ q) :
    0 ≤ psi J x - phi R J x ∧ psi J x - phi R J x ≤ 1/(2^H * √x) := by
  have hp : 0 < x := by linarith
  have ht : (2:ℝ)^H * x ≤ R :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hh) hp.le).trans hs
  have hR : (0:ℝ) < R := (by positivity : (0:ℝ) < 2^H*x).trans_le ht
  obtain ⟨hl,hu⟩ := sandwich hJ hp hr
  refine ⟨sub_nonneg.mpr hu, (show psi J x - phi R J x ≤ (x+1)/R * psi J x by
    linarith only [hl]).trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (psi_half hJ hp) (by positivity : 0 ≤ (x+1)/R))
  have hf : (x+1)/R ≤ 2/(2:ℝ)^H := by
    rw [div_le_div_iff₀ hR (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ 2^H)]
  exact (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 1/(2*√x))).trans (by
    field_simp; exact le_rfl)

end PolylogExtractors.Bin

end

/-! ## The first unit gain, uniformly down to mean one -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem root_gain (ha : 1 ≤ x) : (1+7/(17*x))*√x ≤ √(x+1) := by
  have hx : 0 < x := by linarith
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity : 0 ≤ x+1), mul_pow, sq_sqrt hx.le]
  field_simp
  nlinarith

theorem central_gain (hi : 1 ≤ i) :
    (1+7/(17*(i:ℝ)))*loss i ≤ loss (i+1:ℝ) := by
  have hx : (0:ℝ) < i := by exact_mod_cast hi
  have hs := central_up i hi
  rw [Nat.cast_succ, div_lt_div_iff₀ (by positivity) (by positivity)] at hs
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < √(i:ℝ) by positivity)
  rw [mul_comm (1+_), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (root_gain (by exact_mod_cast hi))
    (loss_nn hx.le)).trans hs.le

theorem retain (hx : 1 ≤ x) (hy : 127*x ≤ y) :
    (1 - 1/(127*x)) * loss y ≤ loss (y-1) := by
  have ht : 0 < y := by linarith
  have hc : 0 < 127*x := by linarith
  have h : (1:ℝ)/y ≤ 1/(127*x) := one_div_le_one_div_of_le hc hy
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (loss_nn ht.le))
  rw [show 1 - 1/y = (y-1)/y by rw [sub_div,div_self ht.ne'], div_mul_eq_mul_div,
    div_le_iff₀ ht, mul_comm (loss _)]
  exact ratio (by linarith) (by linarith)

theorem factors (hx : 1 ≤ x) :
    1 + 2/(5*x) ≤ (1+7/(17*x))*(1-1/(127*x)) := by
  have hp : 0 < x := by linarith
  field_simp
  nlinarith

end PolylogExtractors.Bin

end

/-! ## The finite increment at the balanced allocation -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

theorem step_bound (hi : 1 ≤ i) (hr : 128*(i:ℝ) ≤ R) :
    (1 + 2/(5*(i:ℝ))) * binLoss R i ≤ binLoss R (i+1:ℝ) := by
  have ht : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hR : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  have hw : 0 ≤ (1-1/(127*(i:ℝ))) := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < 127*(i:ℝ))).mpr (by linarith))
  rw [product hR (by positivity) (by linarith), product hR (by positivity) (by linarith),
    ← mul_div_assoc, ← sub_sub]
  apply div_le_div_of_nonneg_right _ (loss_nn (by positivity))
  refine (mul_le_mul_of_nonneg_right (factors ht)
    (mul_nonneg (loss_nn (by positivity)) (loss_nn (by linarith)))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (central_gain hi) (retain ht (by linarith))
    (mul_nonneg hw (loss_nn (by linarith))) (loss_nn (by positivity))

theorem scale_min (hi : 1 ≤ i) (hr : 128*(i:ℝ) ≤ R) :
    (5/14)*√(i:ℝ) ≤ binLoss R i := by
  have ht : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hR : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  refine le_trans ?_ (compare_loss hR (Nat.cast_nonneg i) (by linarith)).1
  have ha : (127:ℝ)/128 ≤ 1 - i/(R:ℝ) := by
    have hh : (i:ℝ)/R ≤ 1/128 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h := (le_div_iff₀ (by positivity : 0 < √(i:ℝ))).mp (central_min hi)
  have hc : (5:ℝ)/14 ≤ (127/128)*(1 / exp 1) := by
    rw [← mul_div_assoc, le_div_iff₀ (exp_pos _)]
    linarith [exp_one_lt_d9]
  refine (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul ha h (by positivity) (by linarith)

theorem gain (hi : 1 ≤ i) (hr : 128*(i:ℝ) ≤ R) :
    1/(7*√(i:ℝ)) ≤ binLoss R (i+1:ℝ) - binLoss R i := by
  have h₁ := step_bound hi hr
  have h₂ := mul_le_mul_of_nonneg_left (scale_min hi hr)
    (show (0:ℝ) ≤ 2/(5*(i:ℝ)) by positivity)
  rw [show 2/(5*(i:ℝ)) * (5/14*√(i:ℝ)) = 1/(7*√(i:ℝ)) by
    field_simp; rw [sq_sqrt (by positivity)]; ring] at h₂
  linarith only [h₁,h₂]

end PolylogExtractors.Bin

end

/-! ## An affine tail that never improves the optimum -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {a : ℝ} {d : ℝ → ℝ} {z : Fin J → ℝ}

private def cap (d : ℝ → ℝ) (a t : ℝ) :=
  max (d t) ((t-a-1) * (1/(7*√a)))

private theorem small_cap (nn : ∀ t, 0 ≤ t → t ≤ a+1 → 0 ≤ d t)
    (hx : 0 ≤ x) (h : x ≤ a+1) : cap d a x = d x := by
  exact max_eq_left ((mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (show 0 ≤ 1/(7*√a) by positivity)).trans (nn _ hx h))

private theorem large_cap (ha : 1 ≤ a) (hx : 16*a ≤ x) : √x/2 ≤ cap d a x := by
  have ha₀ : 0 < a := by linarith
  have hx₀ : 0 < x := by linarith
  have hc : 4*√a ≤ √x := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow, sq_sqrt ha₀.le, sq_sqrt hx₀.le]
    linarith
  refine le_trans ?_ (le_max_right _ _)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have hw := mul_le_mul_of_nonneg_right hc (sqrt_nonneg x)
  rw [← sq, sq_sqrt hx₀.le] at hw
  linarith

private theorem under_cap (ha : 1 ≤ a) (nn : ∀ t, 0 ≤ t → t ≤ a+1 → 0 ≤ d t)
    (inc : ∀ t, 0 ≤ t → t < a → 1/(7*√a) < d (t+1) - d t)
    (h : Best (cap d a) a z) (i : Fin J) : cap d a (z i) = d (z i) := by
  by_cases hs : z i ≤ a + 1
  · exact small_cap nn (h.1.1 i) hs
  obtain ⟨j,hj⟩ := exists_below h.1 (show a < z i by linarith)
  have hne : i ≠ j := by rintro rfl; linarith
  have e := exchange h hne zero_le_one (by linarith)
  rw [small_cap nn (h.1.1 j) (show z j ≤ a+1 by linarith)] at e
  have hstep := inc (z j) (h.1.1 j) hj
  have hlow : d (z j + 1) ≤ cap d a (z j + 1) := le_max_left _ _
  have hhigh : (z i - 1 - a - 1) * (1/(7*√a)) ≤ cap d a (z i - 1) := le_max_right _ _
  rcases max_choice (d (z i)) ((z i - a - 1) * (1/(7*√a))) with he | he
  · exact he
  change cap d a (z i) = _ at he
  rw [he] at e
  exfalso
  linarith only [hstep,e,hlow,hhigh]

theorem cutoff {b : ℝ} (ha : 1 ≤ a) (hb : 16*a ≤ b)
    (hc : ContinuousOn d (Set.Ici 0)) (nn : ∀ t, 0 ≤ t → t ≤ a+1 → 0 ≤ d t)
    (inc : ∀ t, 0 ≤ t → t < a → 1/(7*√a) < d (t+1) - d t)
    (hz : Feasible a z) :
    ∃ v : Fin J → ℝ, Feasible a v ∧
      (∑ i, if b < z i then √(z i)/2 else d (z i)) ≤ ∑ i, d (v i) := by
  have ht : ContinuousOn (cap d a) (Set.Ici 0) :=
    hc.sup (g := fun t => (t-a-1) * (1/(7*√a))) (by fun_prop)
  obtain ⟨v,hv⟩ := exists_best ht J (by linarith : 0 ≤ a)
  have hu := hv.2 z hz
  simp_rw [under_cap ha nn inc hv] at hu
  refine ⟨v,hv.1,le_trans ?_ hu⟩
  apply sum_le_sum
  intro i _
  split
  · exact large_cap ha (hb.trans (show b < z i by assumption).le)
  exact le_max_left _ _

end PolylogExtractors.Bin

end

/-! ## A common cutoff at sixteen times the average for both laws -/

section

open Classical Finset

namespace PolylogExtractors.Bin
open Real Poisson Sampling
variable {R J i j : ℕ} {x y : ℝ}

variable {a : ℕ} {b : ℝ} {z : Fin J → ℝ}

theorem poisson_gain (ha : 1 ≤ a) : 1/(7*√(a:ℝ)) ≤ loss (a+1:ℝ) - loss a := by
  have hx : (0:ℝ) < a := by exact_mod_cast ha
  have hh : 5/14 * √(a:ℝ) ≤ loss a := by
    have he := scale_min (R := 128*a) ha (by push_cast; exact le_rfl)
    refine he.trans (compare_loss (by positivity) hx.le (by push_cast; linarith)).2
  have h := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2/(5*(a:ℝ)) by positivity)
  have hs : (2:ℝ)/(5*a) ≤ 7/(17*a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [show 2/(5*(a:ℝ)) * (5/14*√(a:ℝ)) = 1/(7*√(a:ℝ)) by
    field_simp; rw [sq_sqrt (by positivity)]; ring] at h
  linarith only [h, mul_le_mul_of_nonneg_right hs (loss_nn hx.le), central_gain ha]

theorem infinite_tail (hJ : 0 < J) (ha : 1 ≤ a) (hb : 16*(a:ℝ) ≤ b)
    (hz : Feasible a z) :
    (∑ i, if b < z i then √(z i)/2 else loss (z i)) / (J*(a:ℝ)) ≤ psi J a := by
  obtain ⟨v,hv,hs⟩ := cutoff (by exact_mod_cast ha : (1:ℝ) ≤ a) hb continuous_loss
    (fun _ ht _ => loss_nn ht) (fun _ ht hu => (poisson_gain ha).trans_lt (falling ht hu)) hz
  exact le_trans (div_le_div_of_nonneg_right hs (by positivity))
    (le_psi hJ (by positivity) hv)

theorem finite_tail (ha : 1 ≤ a) (hb : 16*(a:ℝ) ≤ b) (hr : 128*(a:ℝ) ≤ R)
    (hz : Feasible a z) :
    (∑ i, if b < z i then √(z i)/2 else binLoss R (z i)) / (J*(a:ℝ)) ≤ phi R J a := by
  have ht : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hR : 0 < R := by exact_mod_cast (show (0:ℝ) < R by linarith)
  have h : ∀ t : ℝ, 0 ≤ t → t ≤ (a:ℝ)+1 → 0 ≤ binLoss R t := by
    intro t hl hu
    rw [product hR hl (by linarith)]
    exact div_nonneg (mul_nonneg (loss_nn hl) (loss_nn (by linarith)))
      (loss_nn (by positivity))
  obtain ⟨v,hv,hs⟩ := cutoff ht hb (continuous R).continuousOn h
    (fun _ hl hu => (gain ha hr).trans_lt (decrease hl hu (by linarith))) hz
  exact le_trans (div_le_div_of_nonneg_right hs (by positivity)) (le_phi hv (by positivity))

end PolylogExtractors.Bin

end

/-! ## Upper estimates for nonnegative test functions under either cell law -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson
variable {m H n i j R : ℕ} {x z a b t : ℝ} {w f g : ℕ → ℝ}

/-- The same definition for bounded and unbounded counts. -/
@[expose] def Paid (w f : ℕ → ℝ) (a : ℝ) := ∀ S : Finset ℕ, ∑ i ∈ S, f i * w i ≤ a

theorem Paid.of_sum (hg : HasSum (fun i => f i * w i) a) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) : Paid w f a :=
  fun _ => sum_le_hasSum _ (fun i _ => mul_nonneg (hf i) (hw i)) hg

theorem Paid.final (h : Paid w f a) (hs : HasSum (fun i => f i * w i) b) : b ≤ a :=
  le_of_tendsto hs (Filter.Eventually.of_forall h)

theorem Paid.weaken (h : Paid w f a) (he : a ≤ b) : Paid w f b := fun S => (h S).trans he

theorem Paid.replace (h : Paid w f a) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ i, 0 < w i → g i ≤ f i) : Paid w g a := by
  intro S
  refine le_trans (sum_le_sum ?_) (h S)
  intro i _
  rcases (hw i).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_right (he i hp) hp.le

theorem Paid.plus (h : Paid w f a) (k : Paid w g b) : Paid w (fun n => f n + g n) (a+b) := by
  intro S
  simp only [add_mul,sum_add_distrib]
  exact add_le_add (h S) (k S)

theorem Paid.times (h : Paid w f a) (ht : 0 ≤ t) : Paid w (fun n => t*f n) (t*a) := by
  intro S
  simp only [mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) ht

/-- Data used for the approximation. The atom estimate is needed only
after reducing to the smaller of the two complementary binomial means. -/
structure Law (w : ℕ → ℝ) (z a : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  mean : 0 ≤ z
  mass : HasSum w 1
  unit : HasSum (fun i : ℕ => (i:ℝ) * w i) z
  deficit : Paid w (fun i => pos (z-i)) a
  falling : ∀ H, Paid w (fun i => (i.descFactorial H : ℝ)) (z^H)
  variance : Paid w (fun i => ((i:ℝ)-z)^2) z
  mgf : ∀ t H, |t| ≤ 1 → z*t^2 ≤ (H:ℕ) →
    Paid w (fun i => exp (t*(i-z))) (4^H)

end PolylogExtractors.Border

end
