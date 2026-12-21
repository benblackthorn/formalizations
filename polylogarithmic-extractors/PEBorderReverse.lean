module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PEWallRemainder
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

public section
noncomputable section

/-! # The Cauchy kernel and its integrable correction -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial MeasureTheory
variable {m H : ℕ} {x s : ℝ}

theorem base_integral (x : ℝ) :
    Integrable (base x) ∧ (∫ s : ℝ, base x s) = |x| * π := by
  by_cases hx : x = 0
  · subst x
    have h : base 0 = fun _ => 0 := by funext; simp [base]
    rw [h]
    simp
  have he : base x = fun s => (1+(s/x)^2)⁻¹ := by
    funext s
    unfold base
    rw [div_pow, ← div_self (by positivity : x^2 ≠ 0), ← add_div, inv_div]
  rw [he]
  refine ⟨integrable_inv_one_add_sq.comp_div hx,?_⟩
  rw [Measure.integral_comp_div (fun s : ℝ => (1+s^2)⁻¹) x, integral_univ_inv_one_add_sq]
  rfl

theorem diff_integral (hm : 1 ≤ m) (x : ℝ) :
    Integrable (diff m x) ∧ 0 ≤ (∫ s : ℝ, diff m x s) ∧
    (∫ s : ℝ, diff m x s) ≤ J m (x^2)^2 / (1+((m:ℝ)*x)^2) * (π / m) := by
  let a := J m (x^2)^2 / (1+((m:ℝ)*x)^2)
  have ip : (0:ℝ) < m := by exact_mod_cast hm
  have h := (integrable_inv_one_add_mul_sq ip.ne').const_mul a
  have hd : Integrable (diff m x) := by
    apply h.mono'
    · have hv : Continuous (fun s : ℝ => J m (-(s^2))) := by
        exact (core m).continuous.comp (show Continuous (fun z : ℝ => -(z^2)) by fun_prop)
      have hq : Measurable (diff m x) := by
        unfold diff
        exact (((measurable_id.pow_const 2).div (hv.measurable.pow_const 2)).mul
          measurable_const).div (measurable_const.add (measurable_id.pow_const 2))
      exact hq.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (diff_nn _ _ _)]
    exact diff_le m x s
  refine ⟨hd,integral_nonneg (diff_nn _ _),?_⟩
  have hh := integral_mono hd h (fun s => diff_le m x s)
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos ip] at hh
  exact hh

end PolylogExtractors.Wall

end

/-! ## A pointwise integral of polynomials of bounded degree is polynomial -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial MeasureTheory
variable {m H : ℕ} {x s : ℝ}

private theorem formula (x : ℝ) {p : ℝ[X]} (hd : p.natDegree ≤ H) :
    p.eval x = ∑ i ∈ range (H+1), (p.eval (i:ℝ)) *
      (Lagrange.basis (range (H+1)) Nat.cast i).eval x := by
  have h : Set.InjOn (fun i : ℕ => (i:ℝ)) (range (H+1)) :=
    (Nat.cast_injective (R := ℝ)).injOn
  have he : p.degree < ↑(range (H+1)).card := by
    rw [card_range]
    refine lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hd) ?_
    exact_mod_cast Nat.lt_succ_self H
  have hf := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate h he)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] using hf

theorem integrate (f : ℝ → ℝ → ℝ) (hi : ∀ x, Integrable (f x))
    (hp : ∀ s : ℝ, s ≠ 0 → ∃ p : ℝ[X], p.natDegree ≤ H ∧ ∀ x, p.eval x = f x s) :
    ∃ p : ℝ[X], p.natDegree ≤ H ∧ ∀ x, p.eval x = ∫ s, f x s := by
  let a := fun i : ℕ => ∫ s, f (i:ℝ) s
  let u := range (H+1)
  let v := fun i : ℕ => (i:ℝ)
  have h : Set.InjOn v u := (Nat.cast_injective (R := ℝ)).injOn
  let p := Lagrange.interpolate u v a
  refine ⟨p,?_,?_⟩
  · by_cases he : p = 0
    · simp [he]
    have hd : p.degree < ↑(H+1) := by
      simpa only [p,u,card_range] using Lagrange.degree_interpolate_lt a h
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hd)
  intro x
  let w := fun i => (Lagrange.basis u v i).eval x
  have step : ∀ s : ℝ, s ≠ 0 → (∑ i ∈ u, f (v i) s * w i) = f x s := by
    intro s hs
    obtain ⟨p',hd,he⟩ := hp s hs
    simpa only [he] using (formula x hd).symm
  unfold p
  rw [Lagrange.interpolate_apply,eval_finsetSum]
  simp only [eval_mul,eval_C]
  have ht := integral_finsetSum u (f := fun i s => f (v i) s * w i)
    (fun i _ => (hi (v i)).mul_const (w i))
  simp only [integral_mul_const] at ht
  refine ht.symm.trans (integral_congr_ae ?_)
  have hh : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  filter_upwards [hh] with s hs
  exact step s hs

end PolylogExtractors.Wall

end

/-! ## A global polynomial majorant with a localized excess -/

section

open Classical Finset

namespace PolylogExtractors.Wall
open Real Polynomial MeasureTheory
variable {m H : ℕ} {x s : ℝ}

theorem smooth (hm : 1 ≤ m) :
    ∃ p : ℝ[X], p.natDegree ≤ 4*m ∧ ∀ x,
      |x| ≤ p.eval x ∧ p.eval x ≤ |x| + J m (x^2)^2 / (1+((m:ℝ)*x)^2) / m := by
  let f := fun x s => base x s + diff m x s
  have hf : ∀ x, Integrable (f x) := fun x => (base_integral x).1.add (diff_integral hm x).1
  obtain ⟨p,hp,he⟩ := integrate f hf (fun _ hs => polynomial hm hs)
  refine ⟨p * C π⁻¹,?_,fun x => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact hp
  obtain ⟨hi,ha⟩ := base_integral x
  obtain ⟨hd,hl,hu⟩ := diff_integral hm x
  rw [eval_mul,eval_C,he]
  unfold f
  rw [integral_add hi hd,ha,← div_eq_mul_inv]
  constructor
  · exact (le_div_iff₀ pi_pos).mpr (by linarith only [hl])
  rw [div_le_iff₀ pi_pos, add_mul]
  exact add_le_add le_rfl (hu.trans_eq (by ring))

theorem majorant (hm : 1 ≤ m) :
    ∃ p : ℝ[X], p.natDegree ≤ 4*m ∧ ∀ x,
      |x| ≤ p.eval x ∧ p.eval x ≤ |x| + 1 / (1+((m:ℝ)*x)^2) / m + (3*|x|)^(4*m) := by
  obtain ⟨p,hp,he⟩ := smooth hm
  refine ⟨p,hp,fun x => ⟨(he x).1, (he x).2.trans ?_⟩⟩
  rw [add_assoc]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (square_bound m x) (by positivity)) (by positivity)).trans ?_)
  rw [add_div,add_div]
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact add_le_add le_rfl ((div_le_self (by positivity) h).trans (div_le_self
    (by positivity) (by linarith [sq_nonneg ((m:ℝ)*x)])))

end PolylogExtractors.Wall

end

/-! ## The expected approximation error for large means -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem corner (x z : ℝ) (ht : 0 < t) :
    t/2 * (|(x-z)/t| - (x-z)/t) = pos (z-x) := by
  rw [abs_div,abs_of_pos ht,← sub_div,pos]
  rcases le_total z x with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-z),max_eq_right (by linarith : z-x ≤ 0)]
    ring
  rw [abs_of_nonpos (by linarith : x-z ≤ 0),max_eq_left (by linarith : 0 ≤ z-x)]
  field_simp
  ring

theorem large (d : Law w z a) (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : (H:ℝ)/8 ≤ z) (hu : z ≤ extent H B) (hw : ∀ j, w j ≤ 1/√z) :
    Test w z (a + 2400000*√z/H) H B (fun _ => True) := by
  obtain ⟨m,he⟩ := hd
  have hm : 1 ≤ m := by omega
  obtain ⟨P,hp,hg⟩ := Wall.majorant hm
  let L := width H z
  let U : ℝ[X] := C L⁻¹ * (X-C z)
  let Q := C (L/2)*(P.comp U - U)
  have hL : 0 < L := (by positivity : (0:ℝ) < H).trans_le (parameter (by omega : 1 ≤ H) hz).2.1
  have hd : Q.natDegree ≤ H := by
    have e : U.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans
      ((natDegree_sub_le _ _).trans (by simp))
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ?_ (e.trans (by omega))))
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp e).trans (by omega)
  have cmp (i : ℕ) :
      pos (z-i) ≤ Q.eval (i:ℝ) ∧ Q.eval (i:ℝ) ≤ pos (z-i) + L/2 *
        (1/(1+((m:ℝ)*(((i:ℝ)-z)/L))^2)/m + (3*|((i:ℝ)-z)/L|)^H) := by
    have hv : U.eval (i:ℝ) = (i-z)/L := by simp [U,inv_mul_eq_div]
    unfold Q
    rw [eval_mul,eval_C,eval_sub,eval_comp,hv]
    obtain ⟨hl,hr⟩ := hg (((i:ℝ)-z)/L)
    rw [← he] at hr
    rw [← corner (i:ℝ) z hL]
    constructor
    · exact mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) (by positivity)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)
  exact ⟨Q,hd,fun i _ => (cmp i).1,fun i _ hi =>
    (cmp i).2.trans (height h hb hm hz hu hi),
    (paid d hm he hz hw).replace d.nn (fun i _ => (cmp i).2)⟩

end PolylogExtractors.Border

end

/-! ## The two precision regimes -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

@[expose] def Cost (sharp : Bool) (H : ℕ) (z a : ℝ) : ℝ :=
  if sharp then (if z ≤ H/8 then a else √z/2) + 2*z/2^H
  else a + 2400000*√z/H

theorem small_pay (h : 4 ≤ H) (hz : 0 ≤ z) (hu : z ≤ H/8) :
    2*z/2^H ≤ 2400000*√z/H := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hs : √z ≤ H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hz]; nlinarith
  have he : (H:ℝ)^2 ≤ 2^H := by
    clear hs hu hh
    induction H, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      rw [pow_succ (2:ℝ)]
      nlinarith [show (n:ℝ)^2 ≤ 2^n from ih]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : √z*(H:ℝ) ≤ 2^H :=
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (by rwa [← sq])
  linarith only [mul_le_mul_of_nonneg_left hc (sqrt_nonneg z),
    congrArg (fun y : ℝ => y*H) (sq_sqrt hz),
    show 0 ≤ √z*2^H by positivity]

theorem choose_test (d : Law w z a) (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hu : z ≤ extent H B) (sharp : Bool)
    (hh : sharp = true → 8 ≤ H)
    (hw : sharp = false → 0 < z → ∀ j, w j ≤ 1/√z) :
    Test w z (Cost sharp H z a) H B (fun _ => True) := by
  have hz := d.mean
  by_cases e : z ≤ H/8
  · refine (small d h hb e).weaken ?_ (fun _ h => h)
    cases sharp
    · simpa [Cost] using (add_le_add_right (small_pay h hz e) a)
    simp [Cost,e]
  have hp : 0 < z := lt_of_le_of_lt (by positivity) (lt_of_not_ge e)
  cases sharp with
  | false => exact large d h hd hb (le_of_not_ge e) hu (hw rfl hp)
  | true =>
    have h₁ : (8:ℝ) ≤ H := by exact_mod_cast hh rfl
    refine (high d h hb (by linarith) hu).weaken ?_ (fun _ h => h)
    simp only [Cost, e, ↓reduceIte]
    exact le_add_of_nonneg_right (by positivity)

end PolylogExtractors.Border

end

/-! ## Test polynomials with a prescribed set of interpolation nodes -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

@[expose] def Witness (w : ℕ → ℝ) (z a : ℝ) (H B : ℕ) (D : ℕ → Prop) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ H ∧
    (∀ i : ℕ, D i → pos (z-i) ≤ P.eval (i:ℝ)) ∧
    (∀ i : ℕ, D i → i ≤ H → P.eval (i:ℝ) ≤ budget H B ^ 16) ∧
    Paid w (fun i => P.eval (i:ℝ)) a

theorem Test.witness {D : ℕ → Prop} (h : Test w z a H B (fun _ => True)) :
    Witness w z a H B D := by
  obtain ⟨P,hd,hp,hh,ha⟩ := h
  refine ⟨P,hd,fun i _ => hp i trivial,fun i _ hi => ?_,ha⟩
  exact (hh i trivial ((Nat.cast_le.mpr hi).trans (extent_lower _ _))).trans
    (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by decide))

theorem Witness.weaken {D : ℕ → Prop} (h : Witness w z a H B D) (he : a ≤ b) :
    Witness w z b H B D := by
  obtain ⟨P,hd,hp,hh,ha⟩ := h
  exact ⟨P,hd,hp,hh,ha.weaken he⟩

theorem below (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R)
    (he : R ≤ H) (hb : 1 ≤ B) :
    Witness (bin R (z/R)) z (binLoss R z) H B (· ≤ R) := by
  have d := by_mean hR hz hu
  have hj : z ≤ (H:ℝ)+1 := (hu.trans (by exact_mod_cast he : (R:ℝ) ≤ H)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hp i (hi : i ≤ R) :=
    line_exact (show i < H+1 by omega) hj
  refine ⟨linePoly (H+1) H z,line_degree (by omega : H < H+1),
    fun i hi => (hp i hi).ge,?_,d.deficit.replace d.nn ?_⟩
  · intro i hi _
    rw [hp i hi]
    have hd : z ≤ extent H B :=
      hu.trans ((Nat.cast_le.mpr he).trans (extent_lower H B))
    exact (max_le (sub_le_self z (by positivity : 0 ≤ (i:ℝ))) hz).trans
      (hd.trans ((extent_upper (by omega) hb).trans
        (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by decide))))
  intro i hi
  have h : i ≤ R := le_of_not_gt fun g => by rw [bin_zero g] at hi; exact lt_irrefl _ hi
  exact (hp i h).le

end PolylogExtractors.Border

end

/-! ## Conservation of the deficit budget under complementation -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem reverse_cost (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R)
    (h : Paid (bin R ((R-z)/R)) f a)
    (he : ∀ i, i ≤ R → g i = f (R-i) + (z-i))
    (hg : ∀ i, i ≤ R → 0 ≤ g i) :
    Paid (bin R (z/R)) g a := by
  have d := by_mean hR hz hu
  rw [sub_div,div_self (by positivity : (R:ℝ) ≠ 0)] at h
  have h₁ := reverse_sum h
  have h₂ := ((compact R (z/R) (fun _ => z)).unique (d.mass.mul_left z))
  have h₃ := ((compact R (z/R) (fun i : ℕ => (i:ℝ))).unique d.unit)
  let P := fun i => if i ≤ R then g i else 0
  have e : Paid (bin R (z/R)) P a := by
    refine (Paid.of_sum (compact R _ P) d.nn ?_).weaken ?_
    · intro i
      unfold P
      split
      · exact hg _ (by assumption)
      exact le_rfl
    calc
      _ = ∑ i ∈ range (R+1), (f (R-i) + (z-i)) * bin R (z/R) i := by
        apply sum_congr rfl
        intro i hi
        have ht : i ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [show P i = g i by simp [P,ht],he i ht]
      _ ≤ _ := by
        simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,h₂,h₃,mul_one,sub_self,add_zero]
        exact h₁
  refine e.replace d.nn ?_
  intro i hi
  have ht : i ≤ R := le_of_not_gt fun u => by rw [bin_zero u] at hi; exact lt_irrefl _ hi
  simp [P,ht]

end PolylogExtractors.Border

end
