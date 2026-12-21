module

public import PEBorderReverse

public section
noncomputable section

/-! # Reflection pays only one linear correction -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem mirror (hR : 0 < R) (hz : 0 ≤ z) (hu : z ≤ R)
    (h : 4 ≤ H) (hb : 1 ≤ B) (hr : (R:ℝ) ≤ extent H B)
    (d : Test (bin R ((R-z)/R)) (R-z) a H B (fun _ => True)) :
    Witness (bin R (z/R)) z a H B (· ≤ R) := by
  obtain ⟨P,hp,he,ht,ha⟩ := d
  let Q := P.comp (C (R:ℝ) - X) + (C z - X)
  have h₁ (i : ℕ) (hi : i ≤ R) :
      Q.eval (i:ℝ) = P.eval (↑(R-i):ℝ) + (z-i) := by
    rw [Nat.cast_sub hi]
    simp [Q]
  have h₂ (i : ℕ) (hi : i ≤ R) : pos (z-i) ≤ Q.eval (i:ℝ) := by
    have hh := he (R-i) trivial
    rw [Nat.cast_sub hi] at hh
    rw [h₁ i hi,Nat.cast_sub hi]
    have hv := (max_le_iff.mp hh)
    exact max_le (by linarith [hv.2]) (by linarith [hv.1])
  refine ⟨Q,?_,h₂,?_,reverse_cost hR hz hu ha h₁
    (fun i hi => (le_max_right _ _).trans (h₂ i hi))⟩
  · have h₃ (z : ℝ) : (C z - X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    refine (natDegree_add_le _ _).trans (max_le ?_ ((h₃ z).trans (by omega)))
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hp (h₃ _)).trans (Nat.mul_one _).le
  intro i hi _
  rw [h₁ i hi]
  have hx := ht (R-i) trivial ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hr)
  have hy := (hu.trans hr).trans (extent_upper (by omega) hb)
  have hd := big h hb
  have hv : 1 ≤ budget H B := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hv (show 11 ≤ (16:ℕ) by decide))
  linarith only [hx,hy,Nat.cast_nonneg (α:=ℝ) i,
    pow_le_pow_right₀ hv (show 2 ≤ (10:ℕ) by decide),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ budget H B^10 by positivity),
    show 0 ≤ budget H B^10 by positivity]

end PolylogExtractors.Border

end

/-! ## Coarse and sharp approximation in both models -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem poisson_price (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : 0 ≤ z) (hu : z ≤ extent H B) (sharp : Bool)
    (hh : sharp = true → 8 ≤ H) :
    Witness (pois z) z (Cost sharp H z (loss z)) H B (fun _ => True) :=
  (choose_test (infinite hz) h hd hb hu sharp hh (fun _ hp => atoms hp)).witness

theorem bin_price (hR : 0 < R) (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : 0 ≤ z) (hu : z ≤ R) (hr : (R:ℝ) ≤ extent H B)
    (sharp : Bool) (hh : sharp = true → 8 ≤ H) :
    Witness (bin R (z/R)) z (Cost sharp H z (binLoss R z)) H B (· ≤ R) := by
  by_cases e : 2*z ≤ R
  · exact (choose_test (by_mean hR hz hu) h hd hb (hu.trans hr) sharp hh
      (fun _ hp => bin_atoms hR hp e)).witness
  cases sharp with
  | true =>
    exact (choose_test (by_mean hR hz hu) h hd hb (hu.trans hr) true hh
      (fun he => by contradiction)).witness
  | false =>
    have ht := choose_test (by_mean hR (sub_nonneg.mpr hu) (sub_le_self _ hz))
      h hd hb ((sub_le_self _ hz).trans hr) false hh
      (fun _ hp => bin_atoms hR hp (by linarith))
    refine (mirror hR hz hu h hb hr ht).weaken ?_
    simp only [Cost, Bool.false_eq_true, ↓reduceIte,reflection hR hz hu]
    exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith : (R:ℝ)-z ≤ z)) (by norm_num)) (by positivity)) _

/-- No approximation error if every point of the support is a node. -/
@[expose] def binPrice (R H : ℕ) (sharp : Bool) (z : ℝ) :=
  if R ≤ H then binLoss R z else Cost sharp H z (binLoss R z)

theorem bin_witness (hR : 0 < R) (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : 0 ≤ z) (hu : z ≤ R) (hr : (R:ℝ) ≤ extent H B)
    (sharp : Bool) (hh : sharp = true → H < R → 8 ≤ H) :
    Witness (bin R (z/R)) z (binPrice R H sharp z) H B (· ≤ R) := by
  unfold binPrice
  split
  · exact below hR hz hu (by assumption) hb
  exact bin_price hR h hd hb hz hu hr sharp (fun e => hh e (by omega))

end PolylogExtractors.Border

end

/-! ## Pooling the polynomial prices across unequal classes -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {J H R L : ℕ} {x a b : ℝ} {z : Fin J → ℝ}

@[expose] def margin (sharp : Bool) (H : ℕ) (x : ℝ) :=
  if sharp then 2/2^H else 2400000/((H:ℝ)*√x)

theorem sum_sqrt (hx : 0 < x) (h : Feasible x z) :
    ∑ i, √(z i) ≤ J * √x := by
  have e : (∑ i, 2*√x*√(z i)) ≤ ∑ i, (x + z i) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (√x - √(z i)), sq_sqrt hx.le,sq_sqrt (h.1 i)]
  rw [← mul_sum, sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h.2] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*√x by positivity)
  exact e.trans_eq (by nlinarith only [congrArg (fun t : ℝ => J*t) (sq_sqrt hx.le)])

theorem cost_average (hJ : 0 < J) (hH : 1 ≤ H) (hx : 0 < x) (h : Feasible x z)
    (f : ℝ → ℝ) (sharp : Bool)
    (hl : (∑ i, if sharp = true ∧ H/8 < z i then √(z i)/2 else f (z i)) /
      (J*x) ≤ a) :
    (∑ i, Cost sharp H (z i) (f (z i))) / (J*x) ≤ a + margin sharp H x := by
  cases sharp
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Cost, margin] at *
    rw [sum_add_distrib,← sum_div,← mul_sum,add_div]
    apply add_le_add hl
    refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_sqrt hx h) (by norm_num : (0:ℝ) ≤ 2400000))
      (by positivity)) (by positivity)) ?_
    exact le_of_eq (by field_simp; rw [sq_sqrt hx.le])
  · have e (i : Fin J) : Cost true H (z i) (f (z i)) =
        (if true = true ∧ H/8 < z i then √(z i)/2 else f (z i)) + 2*z i/2^H := by
      rcases le_or_gt (z i) (H/8) with t|t
      · simp [Cost,t,not_lt_of_ge t]
      simp [Cost,t,t.not_ge]
    rw [sum_congr rfl (fun i _ => e i)]
    rw [sum_add_distrib,← sum_div,← mul_sum,h.2,add_div]
    exact add_le_add hl (le_of_eq (by simp only [margin, ↓reduceIte]; field_simp))

end PolylogExtractors.Border

end

/-! ## Total price at a feasible allocation -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Poisson Sampling
variable {J H R L : ℕ} {x a b : ℝ} {z : Fin J → ℝ}

theorem poisson_average (hJ : 0 < J) (hH : 1 ≤ H) (hl : 1 ≤ L)
    (hz : Feasible (L:ℝ) z) (sharp : Bool)
    (hh : sharp = true → 128*L ≤ H) :
    (∑ i, Cost sharp H (z i) (loss (z i))) / (J*(L:ℝ)) ≤
      psi J L + margin sharp H L := by
  refine cost_average hJ hH (by positivity) hz loss sharp ?_
  cases sharp
  · simpa [objective] using le_psi hJ (by positivity) hz
  have hb : (128:ℝ)*L ≤ H := by exact_mod_cast hh rfl
  simpa using Bin.infinite_tail hJ hl (by linarith : 16*(L:ℝ) ≤ H/8) hz

theorem finite_average (hJ : 0 < J) (hH : 1 ≤ H) (hl : 1 ≤ L)
    (hz : Feasible (L:ℝ) z) (sharp : Bool)
    (hh : sharp = true → min R (128*L) ≤ H) :
    (∑ i, binPrice R H sharp (z i)) / (J*(L:ℝ)) ≤
      phi R J L + margin sharp H L := by
  by_cases he : R ≤ H
  · have h : 0 ≤ margin sharp H L := by unfold margin; split <;> positivity
    simpa [binPrice,he,binObjective] using
      ((Bin.le_phi hz (by positivity)).trans (le_add_of_nonneg_right h))
  simp only [binPrice,he,↓reduceIte]
  refine cost_average hJ hH (by positivity) hz (binLoss R) sharp ?_
  cases sharp
  · simpa [binObjective] using Bin.le_phi hz (by positivity)
  have hb : (128:ℝ)*L ≤ H := by exact_mod_cast (by have := hh rfl;omega : 128*L ≤ H)
  have hr : (H:ℝ) ≤ R := by exact_mod_cast (by omega : H ≤ R)
  simpa using Bin.finite_tail hl (by linarith : 16*(L:ℝ) ≤ H/8) (hb.trans hr) hz

end PolylogExtractors.Border

end

/-! ## A common Newton certificate for the two moment normalizations -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

@[expose] def charge (H B : ℕ) := budget H B ^ 17

@[expose] def Series (H B t : ℕ) (z a : ℝ) (D : ℕ → Prop)
    (term : ℕ → ℕ → ℝ) (target : ℕ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ,
    (∀ j ≤ t, |c j| ≤ charge H B) ∧
    (∀ n, D n → pos (z-n) ≤ ∑ j ∈ range (t+1), c j * term n j) ∧
    (∑ j ∈ range (t+1), c j * target j) ∈ Set.Icc 0 a

theorem series_value {P : ℝ[X]} {t : ℕ} {D : ℕ → Prop}
    {mon : ℕ → ℕ → ℝ} {c target : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < w i → D i)
    (h : Paid w (fun n => P.eval (n:ℝ)) a)
    (he : ∀ n, D n → 0 ≤ P.eval (n:ℝ))
    (e : ∀ n, D n → ∑ j ∈ range (t+1), c j * mon n j = P.eval (n:ℝ))
    (hs : ∀ j, HasSum (fun n => mon n j * w n) (target j)) :
    (∑ j ∈ range (t+1), c j * target j) ∈ Set.Icc 0 a := by
  have hh : HasSum (fun n : ℕ => P.eval (n:ℝ) * w n)
      (∑ j ∈ range (t+1), c j * target j) := by
    have b := hasSum_sum (s := range (t+1)) (f := fun j n => c j * (mon n j * w n))
      (a := fun j => c j * target j) (fun j _ => (hs j).mul_left (c j))
    apply b.congr_fun
    intro n
    rcases (hw n).eq_or_lt with hz|hz
    · simp [← hz]
    rw [← e n (hd n hz),sum_mul]
    simp only [mul_assoc]
  refine ⟨?_,h.final hh⟩
  refine ge_of_tendsto hh (Filter.Eventually.of_forall fun S => sum_nonneg ?_)
  intro i _
  rcases (hw i).eq_or_lt with hh|hh
  · simp [← hh]
  exact mul_nonneg (he i (hd _ hh)) hh.le

end PolylogExtractors.Border

end

/-! ## The degree cutoff and the support cutoff -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem Witness.series {D : ℕ → Prop} {t : ℕ} {mon : ℕ → ℕ → ℝ} {target : ℕ → ℝ}
    (h : Witness w z a H B D) (hb : 1 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 < w i → D i)
    (ht : t ≤ H) (hr : ∀ i, i ≤ t → D i) (he : t = H ∨ ∀ n, D n → n ≤ t)
    (k : ℕ → ℝ) (hk : ∀ j, |k j| ≤ j.factorial)
    (hu : ∀ n j, k j * mon n j = n.descFactorial j)
    (hs : ∀ j, HasSum (fun n => mon n j * w n) (target j)) :
    Series H B t z a D mon target := by
  obtain ⟨P,hP,hg,hv,ha⟩ := h
  let c := fun j => Majorant.coeff P.eval j * k j
  have e (n : ℕ) (hn : D n) :
      ∑ j ∈ range (t+1), c j * mon n j = P.eval (n:ℝ) := by
    simp only [c,mul_assoc,hu]
    rcases he with r|r
    · subst t
      exact Majorant.reproduce P hP n
    exact Majorant.interpolate P.eval (show n < t+1 from Nat.lt_succ_of_le (r n hn))
  refine ⟨c,?_,fun n hn => (hg n hn).trans_eq (e n hn).symm,
    series_value hw hd ha (fun n hn => (le_max_right _ _).trans (hg n hn)) e hs⟩
  intro j hj
  have h₁ := Majorant.mesh_zero (a := budget H B ^ 16) P.eval j (fun i hi => by
    have d := hr i (hi.trans hj)
    rw [abs_of_nonneg ((le_max_right _ _).trans (hg i d))]
    exact hv i d (hi.trans (hj.trans ht)))
  unfold c
  rw [abs_mul]
  refine (mul_le_mul h₁ (hk _) (abs_nonneg _) (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ (by positivity),charge,pow_succ (budget H B) 16, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two
    ((hj.trans ht).trans (Nat.le_mul_of_pos_left _ hb))) (by unfold budget; positivity)

end PolylogExtractors.Border

end

/-! ## Exact expected values of both Newton series -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real Polynomial Poisson Sampling
variable {m H B i j R : ℕ} {x z a b t p : ℝ} {w f g : ℕ → ℝ}

theorem infinite_series (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : 0 ≤ z) (hu : z ≤ extent H B) (sharp : Bool)
    (hh : sharp = true → 8 ≤ H) :
    Series H B H z (Cost sharp H z (loss z)) (fun _ => True)
      (fun n j => (n.descFactorial j:ℝ)) (fun j => z^j) :=
  (poisson_price h hd hb hz hu sharp hh).series hb (infinite hz).nn
    (fun _ _ => trivial) le_rfl (fun _ _ => trivial) (Or.inl rfl)
    (fun _ => 1) (fun j => by simpa using
      (show (1:ℝ) ≤ j.factorial by exact_mod_cast Nat.factorial_pos j))
    (fun _ _ => one_mul _) (Majorant.Mean.falling z)

theorem finite_series (hR : 0 < R) (h : 4 ≤ H) (hd : 4 ∣ H) (hb : 1 ≤ B)
    (hz : 0 ≤ z) (hu : z ≤ R) (hr : (R:ℝ) ≤ extent H B)
    (sharp : Bool) (hh : sharp = true → H < R → 8 ≤ H) :
    Series H B (min H R) z (binPrice R H sharp z) (· ≤ R)
      (fun n j => (n.choose j:ℝ)) (fun j => (R.choose j:ℝ) * (z/R)^j) := by
  refine (bin_witness hR h hd hb hz hu hr sharp hh).series hb (by_mean hR hz hu).nn
    ?_ (min_le_left _ _) (fun _ hi => hi.trans (min_le_right _ _))
    ?_ (fun j => (j.factorial:ℝ)) (fun _ => (abs_of_nonneg (by positivity)).le)
    (fun n j => by rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul])
    (fun j => choose R j (z/R))
  · intro i hi
    exact le_of_not_gt fun hu => by rw [bin_zero hu] at hi; exact lt_irrefl _ hi
  rcases le_total H R with ht|ht
  · exact Or.inl (min_eq_left ht)
  exact Or.inr fun n hn => le_min (hn.trans ht) hn

end PolylogExtractors.Border

end

/-! ## From bounded weights to the Newton multiplier -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real
variable {H B t : ℕ} {e a : ℝ} {X Y : Type} [Fintype X] {r : X → Y} {keep : X → Prop}

theorem weighted {h : X → ℝ}
    (m : ∀ w : Y → ℝ, Weight w →
      |avg (fun x => if keep x then w (r x)*h x else 0)| ≤ e)
    (c : Y → ℝ) (hc : ∀ y, |c y| ≤ charge H B) :
    avg (fun x => if keep x then c (r x)*h x else 0) ≤ charge H B*e := by
  have hp : 0 < charge H B := by unfold charge budget; positivity
  have hw : Weight (fun y => c y/charge H B) := by
    intro y
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hc _
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (m _ hw)) hp.le)
  rw [← Avg.cmul]
  exact le_of_eq (Avg.cong fun x => by
    split
    · rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact (mul_zero _).symm)

theorem weighted_sum {h : ℕ → X → ℝ}
    (m : ∀ j ≤ t, ∀ w : Y → ℝ, Weight w →
      |avg (fun x => if keep x then w (r x)*h j x else 0)| ≤ e)
    (c : Y → ℕ → ℝ) (hc : ∀ y j, j ≤ t → |c y j| ≤ charge H B) :
    avg (fun x => ∑ j ∈ range (t+1), if keep x then c (r x) j * h j x else 0) ≤
      ((t:ℝ)+1) * (charge H B * e) := by
  rw [Avg.sum]
  refine le_trans (sum_le_sum (s:=range (t+1)) (g:=fun _ => charge H B*e) ?_) ?_
  · intro i hi
    have h₀ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact weighted (m i h₀) (fun y => c y i) (fun y => hc y i h₀)
  simp

end PolylogExtractors.Border

end

/-! ## One transfer bound for cell laws of either kind -/

section

open Classical Finset

namespace PolylogExtractors.Border
open Real
variable {H B t : ℕ} {e a : ℝ} {X Y : Type} [Fintype X] {r : X → Y} {keep : X → Prop}

theorem transfer {z cost : Y → ℝ} {term : ℕ → ℕ → ℝ} {target : Y → ℕ → ℝ}
    {Z : X → ℕ} {D : ℕ → Prop}
    (s : ∀ y, Series H B t (z y) (cost y) D term (target y))
    (d : ∀ x, keep x → D (Z x))
    (m : ∀ j ≤ t, ∀ w : Y → ℝ, Weight w →
      |avg (fun x => if keep x then w (r x)*(term (Z x) j - target (r x) j) else 0)| ≤ e) :
    avg (fun x => if keep x then pos (z (r x)-Z x) else 0) ≤
      avg (fun x => cost (r x)) + ((t:ℝ)+1) * (charge H B * e) := by
  unfold Series at s
  choose c hc hv hp using s
  have h := weighted_sum (h := fun j x => term (Z x) j - target (r x) j) m c hc
  refine le_trans ?_ (add_le_add_right h (avg (fun x => cost (r x))))
  rw [← Avg.add]
  refine Avg.mono fun x => ?_
  have hi := hp (r x)
  by_cases h : keep x
  · simp only [h,↓reduceIte,mul_sub,sum_sub_distrib]
    linarith only [hv (r x) (Z x) (d x h),hi.2]
  simp only [h,↓reduceIte,sum_const_zero,add_zero]
  exact hi.1.trans hi.2

end PolylogExtractors.Border

end
