module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PEBorderCharges

public section
noncomputable section

/-! # Expected tails and local error under both reference laws -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem tail (d : Law w z a) (h : 1 ≤ H) (hz : (H:ℝ)/8 ≤ z) :
    Paid w (fun i => (3 * |((i:ℝ)-z)/width H z|)^H) (2/(4:ℝ)^H) := by
  obtain ⟨hz₀,_,ht,hu,hv⟩ := parameter h hz
  have l := d.mgf (rate H z) H (by rwa [abs_of_pos ht]) hv
  have r := d.mgf (-rate H z) H (by rwa [abs_neg,abs_of_pos ht]) (by rwa [neg_sq])
  have ht := (l.plus r).times (by positivity : 0 ≤ 1/(16:ℝ)^H)
  rw [show (1/(16:ℝ)^H)*(4^H+4^H) = 2/4^H by
    rw [show (16:ℝ) = 4*4 by norm_num, mul_pow]; field_simp; ring] at ht
  exact ht.replace d.nn (fun _ _ => tail_power h hz₀ _)

theorem local_cost (ht : 0 < t) (hu : t ≤ 1) (hw : ∀ j, w j ≤ 1/√z) :
    Paid w (fun i => 1/(1+(t*(i-z))^2)) (8/t * (1/√z)) := by
  intro S
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (discrete z ht hu S) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (by positivity)

theorem center (hm : 1 ≤ m) (he : H = 4*m) (hz : (H:ℝ)/8 ≤ z) (hw : ∀ j, w j ≤ 1/√z) :
    Paid w (fun i => 1/(1+((m:ℝ)*(((i:ℝ)-z)/width H z))^2)/m)
      ((1/(m:ℝ))*(8/(m/width H z)*(1/√z))) := by
  obtain ⟨_,hr,_⟩ := parameter (show 1 ≤ H by omega) hz
  have hl : (m:ℝ) ≤ width H z := le_trans (by exact_mod_cast (show m ≤ H by omega)) hr
  have ht : 0 < width H z := (by positivity : (0:ℝ) < m).trans_le hl
  have hc := (local_cost (by positivity : 0 < (m:ℝ)/width H z) ((div_le_one ht).mpr hl)
    hw).times (by positivity : 0 ≤ 1/(m:ℝ))
  simpa only [div_mul_eq_mul_div,← mul_div_assoc,one_mul,mul_comm (1/(m:ℝ))] using hc

end PolylogExtractors.Border

end

/-! ## Normalization of the two error terms -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {m H n i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem power_bound (h : 1 ≤ H) : (H:ℝ)*√(H:ℝ) ≤ 4^H := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast h
  have he : (H:ℝ) ≤ 2^H := by exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
  have hf : √(H:ℝ) ≤ H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]; nlinarith
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact mul_le_mul he (hf.trans he) (by positivity) (by positivity)

theorem paid_sum (hm : 1 ≤ m) (he : H = 4*m) (hz : 0 < z) :
    width H z/2 * ((1/(m:ℝ))*(8/(m/width H z)*(1/√z)) + 2/4^H) ≤
      2400000*√z/H := by
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have e : (H:ℝ) = 4*m := by exact_mod_cast he
  have h₁ : width H z/2 * ((1/(m:ℝ))*(8/(m/width H z)*(1/√z))) =
      2359296*√z/H := by
    unfold width
    field_simp
    rw [sq_sqrt (by positivity)]
    rw [e]; ring
  have h₂ : width H z/2*(2/4^H) ≤ 192*√z/H := by
    unfold width
    field_simp
    linarith only [power_bound (by omega : 1 ≤ H)]
  rw [mul_add,h₁]
  refine le_trans (add_le_add le_rfl h₂) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [sqrt_nonneg z]) hh.le

theorem paid (d : Law w z a) (hm : 1 ≤ m) (he : H = 4*m)
    (hz : (H:ℝ)/8 ≤ z) (hw : ∀ j, w j ≤ 1/√z) :
    Paid w (fun i => pos (z-i) + width H z/2 *
      (1/(1+((m:ℝ)*(((i:ℝ)-z)/width H z))^2)/m +
       (3*|((i:ℝ)-z)/width H z|)^H)) (a + 2400000*√z/H) := by
  have hp := (parameter (show 1 ≤ H by omega) hz).1
  exact d.deficit.plus ((((center hm he hz hw).plus (tail d (by omega) hz)).times
    (show 0 ≤ width H z/2 by unfold width; positivity)).weaken (paid_sum hm he hp))

end PolylogExtractors.Border

end

/-! ## A common range and budget for the interpolation nodes -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

/-- Upper endpoint `H * 2^B` for controlling the polynomial on integer nodes. -/
@[expose] def extent (H B : ℕ) := (H:ℝ)*2^B
/-- Base size bound `2^(B*H)` for interpolation values and coefficients. -/
@[expose] def budget (H B : ℕ) := (2:ℝ)^(B*H)

/-- One polynomial bounds the deficit from above on `D`. Its size bound up to
`extent H B` is used after reflection. -/
@[expose] def Test (w : ℕ → ℝ) (z a : ℝ) (H B : ℕ) (D : ℕ → Prop) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ H ∧
    (∀ i : ℕ, D i → pos (z-i) ≤ P.eval (i:ℝ)) ∧
    (∀ i : ℕ, D i → (i:ℝ) ≤ extent H B → P.eval (i:ℝ) ≤ budget H B ^ 10) ∧
    Paid w (fun i => P.eval (i:ℝ)) a

theorem Test.weaken {D D' : ℕ → Prop} (h : Test w z a H B D)
    (he : a ≤ b) (ht : ∀ i, D' i → D i) : Test w z b H B D' := by
  obtain ⟨P,hd,h₁,h₂,r⟩ := h
  exact ⟨P,hd,fun i hi => h₁ i (ht i hi), fun i hi => h₂ i (ht i hi),r.weaken he⟩

theorem extent_lower (H B : ℕ) : H ≤ extent H B :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)

theorem big (h : 4 ≤ H) (hb : 1 ≤ B) : 16 ≤ budget H B := by
  unfold budget
  have e : 4 ≤ B*H := le_trans h (Nat.le_mul_of_pos_left _ hb)
  exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_right₀ one_le_two e)

theorem extent_upper (h : 1 ≤ H) (hb : 1 ≤ B) : extent H B ≤ budget H B ^ 2 := by
  unfold extent budget
  rw [sq]
  have q : (H:ℝ) ≤ 2^H := by exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
  exact mul_le_mul (q.trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ hb)))
    (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ h)) (by positivity) (by positivity)

theorem cube (h : 1 ≤ B) (hx : 0 ≤ x) (hu : x ≤ 3 * 2^B) :
    x^H ≤ budget H B ^ 3 := by
  have he : x ≤ ((2:ℝ)^B)^3 := by
    have hh : (3:ℝ) ≤ (2^B)^2 :=
      (by norm_num : (3:ℝ) ≤ 2^2).trans
        (pow_le_pow_left₀ (by norm_num) (by simpa using
          (pow_le_pow_right₀ one_le_two h : (2:ℝ)^1 ≤ 2^B)) _)
    exact hu.trans ((mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^B)).trans_eq
      (by ring))
  refine (pow_le_pow_left₀ hx he H).trans_eq ?_
  unfold budget
  simp only [← pow_mul]
  rw [Nat.mul_right_comm B 3 H]

end PolylogExtractors.Border

end

/-! ## Cardinal polynomials on consecutive integers -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

/-- Falling factorial divided by `i!`, giving the binomial polynomial of order `i`. -/
@[expose] def comb (i : ℕ) : ℝ[X] :=
  C (i.factorial : ℝ)⁻¹ * descPochhammer ℝ i

theorem comb_degree (i : ℕ) : (comb i).natDegree ≤ i :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ i).le

theorem comb_eval (i m : ℕ) : (comb i).eval (m : ℝ) = m.choose i := by
  rw [comb,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]

/-- Lagrange basis polynomial at `i < H` on nodes zero through `H−1`. -/
@[expose] def node (H i : ℕ) : ℝ[X] :=
  let r := H-1-i
  comb i * (C ((-1:ℝ)^r) * (comb r).comp (X - C ((i:ℝ)+1)))

theorem node_degree (hi : i < H) : (node H i).natDegree ≤ H-1 := by
  refine natDegree_mul_le.trans ?_
  refine le_trans (Nat.add_le_add (comb_degree i) (natDegree_C_mul_le _ _)) ?_
  rw [natDegree_comp,natDegree_X_sub_C,mul_one]
  exact (Nat.add_le_add_left (comb_degree _) _).trans (by omega)

theorem node_self (H i : ℕ) : (node H i).eval (i:ℝ) = 1 := by
  let r := H-1-i
  have hc := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-1) r
  rw [neg_neg,ascPochhammer_eval_one] at hc
  rw [node,eval_mul,comb_eval,Nat.choose_self,Nat.cast_one,one_mul,eval_mul,
      eval_C,eval_comp,eval_sub,eval_X,eval_C,show (i:ℝ) - (i+1) = -1 by ring,
      comb,eval_mul,eval_C,mul_left_comm,← hc,inv_mul_cancel₀ (by positivity)]

end PolylogExtractors.Border

end

/-! ## Tail bound for each cardinal polynomial -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem node_past (hi : i < m) :
    (node H i).eval (m:ℝ) =
      m.choose i * ((-1:ℝ)^(H-1-i) * ((m-1-i).choose (H-1-i) : ℝ)) := by
  have e : (m:ℝ) - (i+1) = (↑(m-1-i):ℝ) := by
    rw [Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  rw [node,eval_mul,comb_eval,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_C,e,comb_eval]

theorem node_other (hm : m < H) (h : m ≠ i) : (node H i).eval (m:ℝ) = 0 := by
  rcases h.lt_or_gt with e|e
  · rw [node,eval_mul,comb_eval,Nat.choose_eq_zero_of_lt e,Nat.cast_zero,zero_mul]
  rw [node_past e,Nat.choose_eq_zero_of_lt (show m-1-i < H-1-i by omega)]
  simp

theorem node_outside (hm : H ≤ m) (hi : i < H) :
    |(node H i).eval (m:ℝ)| ≤ (m.choose H:ℝ) * H.choose i := by
  rw [node_past (hi.trans_le hm),abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,Nat.abs_cast,Nat.abs_cast]
  have d : (m-1-i).choose (H-1-i) ≤ (m-i).choose (H-i) := by
    rw [show m-i = m-1-i+1 by omega,show H-i = H-1-i+1 by omega,
        Nat.choose_succ_succ]
    omega
  norm_cast
  rw [Nat.choose_mul hi.le]
  exact Nat.mul_le_mul_left _ d

end PolylogExtractors.Border

end

/-! ## Consecutive interpolation and truncation of the deficit -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

/-- For `j < H`, interpolate deficits through `j` and zeros at subsequent nodes below `H`. -/
@[expose] def linePoly (H j : ℕ) (z : ℝ) : ℝ[X] :=
  ∑ i ∈ range (j+1), C (pos (z-i)) * node H i

theorem line_degree (hj : j < H) :
    (linePoly H j z).natDegree ≤ H-1 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  exact (natDegree_C_mul_le _ _).trans
    (node_degree (by have := mem_range.mp hi; omega))

theorem line_exact (hm : m < H) (hj : z ≤ (j:ℝ)+1) :
    (linePoly H j z).eval (m:ℝ) = pos (z-m) := by
  rw [linePoly,eval_finsetSum,sum_eq_single m]
  · rw [eval_mul,eval_C,node_self,mul_one]
  · intro i _ hi
    rw [eval_mul,node_other hm (Ne.symm hi),mul_zero]
  intro h
  rw [mem_range,not_lt] at h
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast h
  rw [eval_mul,eval_C,pos,max_eq_right (by linarith : z-(m:ℝ) ≤ 0),zero_mul]

/-- Partial binomial sum controlling interpolation growth beyond the last node. -/
@[expose] def toll (H j : ℕ) : ℝ := ∑ i ∈ range (j+1), (H.choose i : ℝ)

theorem toll_pos (H j : ℕ) : 0 ≤ toll H j := by unfold toll; positivity

theorem line_outside (hj : j < H) (hz : 0 ≤ z) (hm : H ≤ m) :
    |(linePoly H j z).eval (m:ℝ)| ≤ z * toll H j * m.choose H := by
  rw [linePoly,eval_finsetSum,toll,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (show 0 ≤ pos (z-i) from le_max_right _ _)]
  have hp : pos (z-i) ≤ z := max_le (sub_le_self _ (by positivity)) hz
  exact (mul_le_mul hp (node_outside hm (by have := mem_range.mp hi;omega))
    (abs_nonneg _) hz).trans_eq (by ring)

end PolylogExtractors.Border

end

/-! ## A bound on the binomial tail -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem toll_le (hj : 8*j ≤ H) : toll H j ≤ (8*1.28/7)^H := by
  have h : (7:ℝ)^j ≤ 1.28^H := calc
    _ ≤ ((1.28:ℝ)^8)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hj
  rw [div_pow,le_div_iff₀ (by positivity),mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 8^H))
  rw [toll,sum_mul,show (8:ℝ) = 1+7 by norm_num,add_pow,sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (show j+1 ≤ H+1 by omega)) (by intros; positivity))
  intro i hi
  simp only [one_pow,one_mul]
  calc
    _ = H.choose i * ((7:ℝ)^(H-i)*7^i) := by
      rw [← pow_add,Nat.sub_add_cancel (by have := mem_range.mp hi;omega)]
    _ ≤ _ := by
      rw [mul_left_comm (H.choose i:ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)

theorem toll_price (hz : 0 ≤ z) (hu : z ≤ H/8) (hj : 8*j ≤ H) :
    toll H j * (z^H / H.factorial) ≤ 1 / 2^H := by
  have hf : (H:ℝ)^H / H.factorial ≤ 2.72^H := by
    refine (pow_div_factorial_le_exp _ (Nat.cast_nonneg _) H).trans ?_
    simpa only [mul_one] using (exp_natCast_mul H 1).le.trans
      (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) H)
  calc
    _ ≤ (8*1.28/7)^H * ((H/8:ℝ)^H / H.factorial) :=
      mul_le_mul (toll_le hj) (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hu _)
        (by positivity)) (by positivity) (by positivity)
    _ = (8*1.28/7)^H * ((H:ℝ)^H / H.factorial) / 8^H := by
      rw [div_pow (H:ℝ), div_right_comm, ← mul_div_assoc]
    _ ≤ (8*1.28/7)^H * 2.72^H / 8^H := by gcongr
    _ ≤ _ := by
      rw [← mul_pow,← div_pow]
      simpa only [div_pow,one_pow] using
        (pow_le_pow_left₀ (by norm_num) (by norm_num :
          (8*1.28/7:ℝ)*2.72/8 ≤ 1/2) H)

end PolylogExtractors.Border

end

/-! ## The binomial penalty on the interpolation nodes -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem choose_height (hb : 1 ≤ B) (hi : (i:ℝ) ≤ extent H B) :
    (i.choose H:ℝ) ≤ budget H B^3 := by
  have hf : (0:ℝ) < H.factorial := by positivity
  calc
    _ = (i.descFactorial H : ℝ) / H.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
        mul_comm,mul_div_cancel_right₀ _ hf.ne']
    _ ≤ (i:ℝ)^H / H.factorial :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow i H) hf.le
    _ ≤ (extent H B)^H / H.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) hf.le
    _ = ((H:ℝ)^H / H.factorial) * (2^B)^H := by rw [extent,mul_pow,div_mul_eq_mul_div]
    _ ≤ 3^H * (2^B)^H := mul_le_mul_of_nonneg_right (Majorant.factorial_bound H) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact cube hb (by positivity) le_rfl

theorem low_cost (h : 4 ≤ H) (hb : 1 ≤ B) (hj : 8*j ≤ H)
    (hz : 0 ≤ z) (hu : z ≤ extent H B) (hi : (i:ℝ) ≤ extent H B) :
    pos (z-i) + (2*z*toll H j) * i.choose H ≤ budget H B^10 := by
  have hd := big h hb
  have hd' : 1 ≤ budget H B := by linarith
  have he := hu.trans (extent_upper (by omega) hb)
  have hp : pos (z-i) ≤ budget H B^2 :=
    (max_le (sub_le_self z (by positivity : 0 ≤ (i:ℝ))) hz).trans he
  have ht : toll H j ≤ budget H B :=
    (toll_le hj).trans ((pow_le_pow_left₀ (by norm_num)
      (by norm_num : 8*1.28/7 ≤ (2:ℝ)) H).trans
      (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ hb)))
  have hr := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two) ht
    (toll_pos _ _) (by positivity)) (choose_height hb hi) (by positivity)
      (by positivity)
  refine (add_le_add hp hr).trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hd' (show 7 ≤ (10:ℕ) by decide))
  linarith only [pow_le_pow_right₀ hd' (show 2 ≤ (6:ℕ) by decide),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ budget H B^6 by
      positivity),show 0 ≤ budget H B^6 by positivity]

end PolylogExtractors.Border

end
