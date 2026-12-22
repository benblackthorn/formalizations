module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import PEBorderBelow

public section
noncomputable section

/-! # Small means at the cutoff one eighth of the degree -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem Law.choose (d : Law w z a) (H : ℕ) :
    Paid w (fun i => (i.choose H : ℝ)) (z^H / H.factorial) := by
  have hv : 0 < (H.factorial:ℝ) := by positivity
  have q := (d.falling H).times (inv_nonneg.mpr hv.le)
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    inv_mul_cancel_left₀ hv.ne',inv_mul_eq_div] at q
  exact q

theorem small (d : Law w z a) (h : 4 ≤ H) (hb : 1 ≤ B)
    (hu : z ≤ H/8) : Test w z (a+2*z/2^H) H B (fun _ => True) := by
  let j := H/8
  have hj : 8*j ≤ H := Nat.mul_div_le _ _
  have hz := d.mean
  have h₁ : z ≤ (j:ℝ)+1 := by
    have h₂ : (H:ℝ) ≤ 8*((j:ℝ)+1) := by exact_mod_cast (by unfold j; omega : H ≤ 8*(j+1))
    linarith
  have hv : j < H := by omega
  let Q := linePoly H j z + C (z*toll H j) * comb H
  have he (i : ℕ) :
      pos (z-i) ≤ Q.eval (i:ℝ) ∧
        Q.eval (i:ℝ) ≤ pos (z-i) + 2*z*toll H j * i.choose H := by
    unfold Q
    rw [eval_add,eval_mul,eval_C,comb_eval]
    rcases lt_or_ge i H with hi|hi
    · rw [line_exact hi h₁,Nat.choose_eq_zero_of_lt hi]
      simp
    have hh : (H:ℝ) ≤ i := by exact_mod_cast hi
    have ha := abs_le.mp (line_outside hv hz hi)
    rw [show pos (z-i) = 0 from max_eq_right (by linarith)]
    constructor <;> linarith [ha.1,ha.2]
  refine ⟨Q,(natDegree_add_le _ _).trans (max_le
    ((line_degree hv).trans (Nat.sub_le _ _))
    ((natDegree_C_mul_le _ _).trans (comb_degree _))),fun i _ => (he i).1,
    fun i _ hi => (he i).2.trans (low_cost h hb hj hz
      (le_trans (by linarith : z ≤ H) (extent_lower _ _)) hi),?_⟩
  have f := (d.choose H).times (mul_nonneg
      (by positivity : (0:ℝ) ≤ 2*z) (toll_pos H j))
  refine ((d.deficit.plus f).replace d.nn (fun i _ => (he i).2)).weaken ?_
  rw [mul_assoc (2*z)]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (toll_price hz hu hj)
    (by positivity : 0 ≤ 2*z)).trans_eq (by ring)) _

end PolylogExtractors.Border

end

/-! ## Taking the mean of a quadratic with a centered linear term -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem Paid.sums (h : Paid w f a) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    ∃ v, HasSum (fun i => f i * w i) v ∧ v ≤ a := by
  have hs : Summable (fun i => f i * w i) :=
    summable_of_sum_le (fun i => mul_nonneg (hf i) (hw i)) h
  exact ⟨_,hs.hasSum,h.final hs.hasSum⟩

theorem Law.centered (d : Law w z a) :
    HasSum (fun i : ℕ => ((i:ℝ)-z)*w i) 0 := by
  simpa only [mul_one,sub_self,sub_mul] using d.unit.sub (d.mass.mul_left z)

theorem square_sum (d : Law w z a) (hz : 0 < z) :
    Paid w (fun i => ((i:ℝ)-z-√z)^2 / (4*√z)) (√z/2) := by
  obtain ⟨v,hv,he⟩ := d.variance.sums d.nn (fun i => sq_nonneg _)
  have hs := ((hv.sub (d.centered.mul_left (2*√z))).add (d.mass.mul_left z)).div_const (4*√z)
  rw [mul_zero,sub_zero,mul_one] at hs
  have hd : (v+z)/(4*√z) ≤ √z/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt hz.le]
  refine (Paid.of_sum ?_ d.nn (fun i => by positivity : ∀ i : ℕ,
    0 ≤ ((i:ℝ)-z-√z)^2 / (4*√z))).weaken hd
  apply hs.congr_fun
  intro i
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination w i * sq_sqrt hz.le

theorem square_max (hz : 0 < z) (x : ℝ) : pos (z-x) ≤ (x-z-√z)^2/(4*√z) := by
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (x-z+√z)]

end PolylogExtractors.Border

end

/-! ## The upper polynomial above the exact-profile cutoff -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem high (d : Law w z a) (h : 4 ≤ H) (hb : 1 ≤ B) (hz : 1 ≤ z)
    (hu : z ≤ extent H B) :
    Test w z (√z/2) H B (fun _ => True) := by
  have hp : 0 < z := by linarith
  let P := C ((4*√z)⁻¹) * (X-C z-C (√z))^2
  have he (i : ℕ) : P.eval (i:ℝ) = ((i:ℝ)-z-√z)^2/(4*√z) := by
    simp only [P,eval_mul,eval_C,eval_pow,eval_sub,eval_X,div_eq_inv_mul]
  refine ⟨P,?_,fun i _ => by rw [he]; exact square_max hp _,?_,?_⟩
  · have hd : (X-C z-C (√z)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (by simp)) (by simp))
    exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans
      (by omega))
  · intro i _ hi
    rw [he]
    have he := extent_upper (by omega : 1 ≤ H) hb
    have hs : 1 ≤ √z := by simpa using sqrt_le_sqrt hz
    have ht : √z ≤ z := by nlinarith [sq_sqrt hp.le]
    have ha : |(i:ℝ)-z-√z| ≤ 2*budget H B^2 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith⟩
    refine (div_le_self (sq_nonneg _) (by linarith : 1 ≤ 4*√z)).trans ?_
    have h₁ := big h hb
    have h₂ : 1 ≤ budget H B := by linarith
    have hv := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hv
    refine hv.trans ?_
    have hr : 2*budget H B^2 ≤ budget H B^3 := by
      rw [pow_succ]; exact (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    have hz := pow_le_pow_left₀ (by positivity) hr 2
    rw [← pow_mul] at hz
    exact hz.trans (pow_le_pow_right₀ h₂ (by decide))
  simpa only [he] using square_sum d hp

end PolylogExtractors.Border

end

/-! ## Pointwise control at all nodes up to the largest possible mean -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem ceiling (ha : 16 ≤ a) :
    a^2 + (192*a^2)/2 * (1+a^3) ≤ a^10 := by
  have h₀ : 1 ≤ a := by linarith
  have h : (192:ℝ) ≤ a^2 := by nlinarith
  have h₁ : 192*a^2 ≤ a^4 :=
    (mul_le_mul_of_nonneg_right h (sq_nonneg a)).trans_eq (by ring)
  have h₂ : 1+a^3 ≤ 2*a^3 := by linarith [one_le_pow₀ h₀ (n := 3)]
  have h₃ : a^2 + a^7 ≤ a^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ h₀ (show 8 ≤ (10:ℕ) by decide))
    linarith only [show 0 ≤ a^7 by positivity, pow_le_pow_right₀ h₀ (show 2 ≤ (7:ℕ) by decide),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ a^7 by positivity)]
  apply le_trans _ h₃
  refine add_le_add le_rfl ?_
  exact (mul_le_mul (div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂
    (by positivity) (by positivity)).trans_eq (by ring)

theorem height (h : 4 ≤ H) (hb : 1 ≤ B) (hm : 1 ≤ m)
    (hz : (H:ℝ)/8 ≤ z) (hu : z ≤ extent H B) (hi : (i:ℝ) ≤ extent H B) :
    pos (z-i) + width H z/2 *
      (1/(1+((m:ℝ)*(((i:ℝ)-z)/width H z))^2)/m +
        (3*|((i:ℝ)-z)/width H z|)^H) ≤ budget H B ^ 10 := by
  obtain ⟨hz₀,hr,_⟩ := parameter (show 1 ≤ H by omega) hz
  have ht : 0 < width H z := lt_of_lt_of_le (by positivity : (0:ℝ) < H) hr
  have he := extent_upper (show 1 ≤ H by omega) hb
  have hc := cube (H := H) hb (by positivity : 0 ≤ 3*|((i:ℝ)-z)/width H z|) (by
    rw [abs_div,abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 2^B))
    rw [mul_comm]
    change |(i:ℝ)-z| ≤ extent H B
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],by linarith⟩)
  have hs : width H z ≤ 192 * budget H B ^2 := by
    rw [width,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    nlinarith [sq_nonneg (√(H:ℝ)-√z),sq_sqrt hz₀.le,sq_sqrt (Nat.cast_nonneg (α := ℝ) H),
      extent_lower H B]
  refine le_trans ?_ (ceiling (big h hb))
  apply add_le_add ((Majorant.bound_small hz₀.le).2.trans (hu.trans he))
  refine mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num)) (add_le_add ?_ hc)
    (by positivity) (by positivity)
  exact (div_le_self (by positivity) (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans
    (div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _)))

end PolylogExtractors.Border

end

/-! ## A reflected Chebyshev polynomial at positive and negative arguments -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial Polynomial.Chebyshev
variable {m H : ℕ} {x s : ℝ}

/-- Shift the Chebyshev polynomial `Tₘ` to the unit interval by substituting `1−2X`. -/
@[expose] def core (m : ℕ) := (T ℝ m).comp (1 - 2*X)
/-- Value of `Tₘ(1−2x)` used to normalize the remainder at negative squares. -/
@[expose] def J (m : ℕ) (x : ℝ) := (core m).eval x

theorem degree (m : ℕ) : (core m).natDegree ≤ m := by
  rw [core, natDegree_comp, natDegree_T]
  have h : (1 - 2 * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  simpa using Nat.mul_le_mul_left m h

theorem at_arg (m : ℕ) (x : ℝ) : J m x = (T ℝ m).eval (1 - 2*x) := by
  simp [J,core,eval_comp]

theorem recur (m : ℕ) (x : ℝ) :
    J (m+2) x = 2*(1-2*x)*J (m+1) x - J m x := by
  simp only [at_arg, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub,
    eval_mul, eval_ofNat, eval_X]

theorem inside (m : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1) : |J m x| ≤ 1 := by
  rw [at_arg]
  exact abs_eval_T_real_le_one _ (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem zero (x : ℝ) : J 0 x = 1 := by simp [at_arg]
theorem one (x : ℝ) : J 1 x = 1-2*x := by simp [at_arg]

theorem outside (m : ℕ) (s : ℝ) :
    1+2*(m:ℝ)^2*s^2 ≤ J m (-(s^2)) ∧
    (2*m+1:ℝ)*2*s^2 ≤ J (m+1) (-(s^2)) - J m (-(s^2)) := by
  induction m with
  | zero => simp [zero, one]
  | succ m ih =>
    rw [recur]
    push_cast
    have ht : 1 ≤ J (m+1) (-(s^2)) := by
      linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2*m^2) (sq_nonneg s),
        mul_nonneg (by positivity : (0:ℝ) ≤ (2*m+1)*2) (sq_nonneg s)]
    constructor
    · linarith
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg s)]

end PolylogExtractors.Wall

end

/-! ## Bounds on the real line -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial Polynomial.Chebyshev
variable {m H : ℕ} {x s : ℝ}

theorem beyond (m : ℕ) (hx : 1 ≤ x) : |J m x| ≤ (9*x)^m := by
  have hv : 1 ≤ 9*x := by linarith
  have h : |1-2*x| ≤ 2*x := abs_le.mpr ⟨by linarith,by linarith⟩
  induction m using Nat.twoStepInduction with
  | zero => simp [zero]
  | one => rw [one, pow_one]; linarith
  | more m ih ih' =>
    rw [recur]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₁ : (9*x)^m ≤ (9*x)^(m+1) := pow_le_pow_right₀ hv (by omega)
    have h₂ : |J m x| ≤ (9*x)^(m+1) := ih.trans h₁
    rw [pow_succ' _ (m+1)]
    have hu : 0 ≤ (9*x)^(m+1) := (abs_nonneg _).trans ih'
    refine le_trans (add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) ih'
        (abs_nonneg _) (by linarith)) h₂) ?_
    nlinarith [mul_le_mul_of_nonneg_right hx hu]

theorem square_bound (m : ℕ) (x : ℝ) :
    J m (x^2)^2 ≤ 1 + (3*|x|)^(4*m) := by
  rcases le_total (x^2) 1 with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simpa using pow_le_pow_left₀ (abs_nonneg _) (inside m (sq_nonneg x) h) 2
  have hh := pow_le_pow_left₀ (abs_nonneg _) (beyond m h) 2
  rw [sq_abs] at hh
  apply le_trans hh
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← pow_mul, show 4*m = 2*(m*2) by omega, pow_mul (3*|x|), mul_pow (3:ℝ), sq_abs]
  norm_num

theorem normalizer (m : ℕ) (s : ℝ) :
    1+((m:ℝ)*s)^2 ≤ J m (-(s^2)) := by
  rw [mul_pow]
  linarith [mul_nonneg (sq_nonneg (m:ℝ)) (sq_nonneg s), (outside m s).1]

end PolylogExtractors.Wall

end

/-! ## Polynomiality by cancellation at the reflected node -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial Polynomial.Chebyshev
variable {m H : ℕ} {x s : ℝ}

theorem core_eval (m : ℕ) (x : ℝ) : (core m).eval x = J m x := rfl

/-- Rational kernel `x²/(x²+s²)` to be majorized by a polynomial. -/
@[expose] def base (x s : ℝ) := x^2 / (x^2+s^2)
/-- Nonnegative correction `s²/(x²+s²) * (J m (x²) / J m (−s²))²` for the polynomial majorant of
`base`. -/
@[expose] def diff (m : ℕ) (x s : ℝ) :=
  s^2 / J m (-(s^2))^2 * J m (x^2)^2 / (x^2+s^2)

theorem positive (m : ℕ) (s : ℝ) : 0 < J m (-(s^2)) :=
  lt_of_lt_of_le (by positivity) (normalizer m s)

theorem quotient (hm : 1 ≤ m) (s : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ 2*m ∧
      X + C (s^2/J m (-(s^2))^2) * core m^2 = (X-C (-(s^2))) * q := by
  let a := X + C (s^2/J m (-(s^2))^2) * core m^2
  have hd : X-C (-(s^2)) ∣ a := by
    rw [dvd_iff_isRoot,IsRoot]
    have hn := positive m s
    simp only [a,eval_add,eval_X,eval_mul,eval_pow,eval_C]
    rw [core_eval,div_mul_cancel₀ _ (by positivity : J m (-(s^2))^2 ≠ 0)]
    ring
  have hdeg : a.natDegree ≤ 2*m := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_X]; omega
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C,natDegree_pow]
    have := degree m
    omega
  by_cases ha : a = 0
  · exact ⟨0, by simp, by rw [mul_zero]; exact ha⟩
  obtain ⟨q,hq⟩ := hd
  exact ⟨q, (natDegree_le_of_dvd (dvd_of_mul_left_eq _ hq.symm) ha).trans hdeg, hq⟩

theorem polynomial (hm : 1 ≤ m) (hs : s ≠ 0) :
    ∃ p : ℝ[X], p.natDegree ≤ 4*m ∧ ∀ x, (p.eval x) = base x s + diff m x s := by
  obtain ⟨q,hq,he⟩ := quotient hm s
  refine ⟨q.comp (X^2),?_,fun x => ?_⟩
  · rw [natDegree_comp, natDegree_X_pow]; omega
  have ht := congrArg (Polynomial.eval (x^2)) he
  simp only [eval_add,eval_X,eval_mul,eval_pow,eval_C,eval_sub,sub_neg_eq_add,core_eval] at ht
  rw [base, diff, ← add_div, ht, mul_div_cancel_left₀ _ (by positivity : x^2+s^2 ≠ 0)]
  simp [eval_comp]

end PolylogExtractors.Wall

end

/-! ## Concentration of the approximation error -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial Polynomial.Chebyshev
variable {m H : ℕ} {x s : ℝ}

theorem diff_nn (m : ℕ) (x s : ℝ) : 0 ≤ diff m x s := by unfold diff; positivity

theorem fraction (m : ℕ) (x s : ℝ) :
    s^2 * (1+((m:ℝ)*x)^2) * (1+((m:ℝ)*s)^2) ≤
      (x^2+s^2) * J m (-(s^2))^2 := by
  have hs : s^2 * (1+((m:ℝ)*x)^2) ≤ (x^2+s^2) * (1+((m:ℝ)*s)^2) := by
    linarith only [sq_nonneg x, sq_nonneg ((m:ℝ)*s^2)]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (normalizer m s) 2)
    (by positivity)

theorem diff_le (m : ℕ) (x s : ℝ) :
    diff m x s ≤ (J m (x^2)^2/(1+((m:ℝ)*x)^2)) * (1+((m:ℝ)*s)^2)⁻¹ := by
  have hv := positive m s
  by_cases hs : s = 0
  · subst s
    have e : diff m x 0 = 0 := by simp [diff]
    rw [e]; positivity
  unfold diff
  rw [← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (fraction m x s) (sq_nonneg (J m (x^2)))]

end PolylogExtractors.Wall

end
