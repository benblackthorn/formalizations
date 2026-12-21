module

public import PESharpOrdinary

public section
noncomputable section

/-! # One uniform explicit algorithm at the longest length in every regime -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem at_half (hc : 1 ≤ C) (g : Quality A C m)
    (a : ∀ p, T p → p.standard A (C*rate precision) m)
    (h : ∀ p, T p → p.r = 0) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  have c := factor hc
  apply Attain.toggle (Decides.eq (g:=fun _ => 0) ((inputs c a).lack m) (.const 0))
  · exact optimum_half c (fun p t => a p t.1) 1
      (fun p t => ⟨h p t.1,by rw [t.2]⟩)
  have y := inputs c (T:=fun p => T p ∧ p.lack m ≠ 0) (fun p t => a p t.1)
  apply Attain.toggle (Decides.eq (g:=fun _ => 1) (y.lack m) (.const 1))
  · exact optimum_half c (fun p t => a p t.1.1) 0
      (fun p t => ⟨h p t.1.1,t.2⟩)
  refine (from_curve hc g 0 (T:=fun p => (T p ∧ p.lack m ≠ 0) ∧ p.lack m ≠ 1)
    (fun p t => a p t.1.1) (fun _ _ => Or.inl rfl)).resize ?_
  rintro p ⟨⟨t,h₀⟩,h₁⟩
  simp [Context.optimalBits,h p t,show ¬ p.lack m ≤ 1 by omega,Prev]

theorem positive_loss (hc : 1 ≤ C) (g : Quality A C m)
    (a : ∀ p, T p → p.standard A (C*rate precision) m)
    (h : ∀ p, T p → p.r ≠ 0) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  have c := factor hc
  apply Attain.toggle (Decides.eq (g:=fun _ => 0) ((inputs c a).lack m) (.const 0))
  · exact optimum_zero c (fun p t => a p t.1) (fun p t => ⟨h p t.1,t.2⟩)
  have y := inputs c (T:=fun p => T p ∧ p.lack m ≠ 0) (fun p t => a p t.1)
  apply Attain.toggle (y.second_test m)
  · exact optimum_quarter c (fun p t => a p t.1.1) (fun _ t => t.2)
  exact optimum_gain hc g (fun p t => a p t.1.1) (fun p t => ⟨h p t.1.1,t.1.2,t.2⟩)

theorem longest_of (f : JointCells.Curve A) : Longest A := by
  obtain ⟨C,hc,g⟩ := f
  refine ⟨C*rate precision,le_trans (by decide) (factor hc),?_⟩
  intro m
  have u := inputs (factor hc) (T:=fun p => p.standard A (C*rate precision) m)
    (m:=m) (A:=A) (fun _ t => t)
  change Attain (fun p => p.standard A (C*rate precision) m) m (fun p => p.optimalBits m p.r)
  apply Attain.toggle (Decides.eq (g:=fun _ => 0) u.r (.const 0))
  · exact at_half hc (g m) (fun _ t => t.1) (fun _ t => t.2)
  exact positive_loss hc (g m) (fun _ t => t.1) (fun _ t => t.2)

end PolylogExtractors.Maximum

end

/-! ## The equal allocation as a witness for the finite profile -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson Sampling
variable {l R J : ℕ} {d c : ℝ}

theorem equal_mass (h : 0 < l) (j : 0 < J) (R : ℕ) :
    binLoss R l / √(l:ℝ) ≤ phi R J l * √(l:ℝ) := by
  have z : Feasible (l:ℝ) (fun _ : Fin J => (l:ℝ)) := ⟨fun _ => by positivity,by simp⟩
  have s := Bin.le_phi (R := R) z (by positivity)
  rw [binObjective,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_mul_left _ _ (by positivity)] at s
  rw [div_le_iff₀ (by positivity),mul_assoc,← sq,sq_sqrt (by positivity)]
  exact (div_le_iff₀ (by positivity)).mp s

theorem central (h : 0 < l) (r : l < R)
    (b : d ≤ loss l / √(l:ℝ)) (a : 0 ≤ c)
    (g : c ≤ (1-(l:ℝ)/R)*exp (((l:ℝ)/R)/2)) :
    c*d ≤ binLoss R l / √(l:ℝ) := by
  have u : (0:ℝ) < R := by exact_mod_cast h.trans r
  refine (mul_le_mul_of_nonneg_left b a).trans ?_
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),
    Bin.shortfall (h.trans r) r.le le_rfl (le_add_of_nonneg_right zero_le_one),
    at_floor (Nat.cast_nonneg _), Nat.floor_natCast]
  refine (mul_le_mul_of_nonneg_right g (mul_nonneg (Nat.cast_nonneg _)
    (mass_nonneg (Nat.cast_nonneg _) _))).trans ?_
  have step := mul_le_mul_of_nonneg_left (binomial_gain h r)
    (show 0 ≤ ((R:ℝ)-l)*(l/(R:ℝ)) by
      have : (l:ℝ) ≤ R := by exact_mod_cast r.le
      exact mul_nonneg (sub_nonneg.mpr this) (by positivity))
  refine le_trans (le_of_eq ?_) step
  field_simp

theorem exp_linear {t x : ℝ} (a : 0 ≤ x) (b : x ≤ t) (u : t ≤ 1) :
    (1-t)*(1+t/2) ≤ (1-x)*exp (x/2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (x/2))
    (sub_nonneg.mpr (b.trans u)))
  linarith only [mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ 1+t+x)]

theorem central_from (h : 0 < l) (j : 0 < J)
    (b : d ≤ loss l / √(l:ℝ)) {x : ℝ}
    (g : (l:ℝ)/R ≤ x) (a : 0 ≤ x) (u : x ≤ 1) (r : l < R) :
    (1-x)*(1+x/2)*d ≤ phi R J l * √(l:ℝ) :=
  (central h r b (mul_nonneg (sub_nonneg.mpr u) (by positivity))
    (exp_linear (by positivity) g u)).trans (equal_mass h j R)

end PolylogExtractors.Shortfall

end

/-! ## Two equal groups of observations with unequal means -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real

theorem two_masses {l x y : ℝ} {J : ℕ} (j : 0 < J) (a : 0 ≤ x) (b : 0 ≤ y)
    (h : 0 < l) (e : x+y = 2*l) (R : ℕ) :
    (binLoss R x + binLoss R y)/(2*√l) ≤ phi R (J+J) l * √l := by
  let z (i : Fin (J+J)) : ℝ := Fin.addCases (m := J) (n := J) (fun _ => x) (fun _ => y) i
  have hz (f : ℝ → ℝ) : ∑ i, f (z i) = J*(f x+f y) := by
    rw [Fin.sum_univ_add]
    simp only [z,Fin.addCases_left,Fin.addCases_right,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  have t : Feasible l z := by
    constructor
    · intro i
      refine Fin.addCases (m := J) (n := J) (motive := fun i => 0 ≤ z i) ?_ ?_ i
      · intro i; simpa [z] using a
      intro i; simpa only [z,Fin.addCases_right] using b
    have s := hz id
    simp only [id_eq,e] at s
    rw [s,Nat.cast_add]
    ring
  have q := Bin.le_phi (R := R) t h.le
  rw [binObjective,hz (binLoss R),Nat.cast_add,show ((J:ℝ)+J)*l = J*(2*l) by ring,
    mul_div_mul_left _ _ (by positivity)] at q
  rw [div_le_iff₀ (by positivity)]
  refine ((div_le_iff₀ (by positivity)).mp q).trans_eq ?_
  linear_combination -(2*phi R (J+J) l)*sq_sqrt h.le

theorem value_4_1 :
    0.354 * (2*√(1:ℝ)) ≤ binLoss 4 (3/5) + binLoss 4 (7/5) := by
  rw [Bin.shortfall (R := 4) (j := 0) (x := 3/5)
    (by decide) (by decide) (by norm_num) (by norm_num),
    Bin.shortfall (R := 4) (j := 1) (x := 7/5) (by decide) (by decide) (by norm_num) (by norm_num)]
  norm_num [Sampling.bin,Nat.choose]

theorem value_8_1 :
    0.354 * (2*√(1:ℝ)) ≤ binLoss 8 (3/5) + binLoss 8 (7/5) := by
  rw [Bin.shortfall (R := 8) (j := 0) (x := 3/5)
    (by decide) (by decide) (by norm_num) (by norm_num),
    Bin.shortfall (R := 8) (j := 1) (x := 7/5) (by decide) (by decide) (by norm_num) (by norm_num)]
  norm_num [Sampling.bin,Nat.choose]

theorem value_8_2 :
    0.354 * (2*√(2:ℝ)) ≤ binLoss 8 (8/5) + binLoss 8 (12/5) := by
  rw [Bin.shortfall (R := 8) (j := 1) (x := 8/5)
    (by decide) (by decide) (by norm_num) (by norm_num),
    Bin.shortfall (R := 8) (j := 2) (x := 12/5) (by decide) (by decide) (by norm_num) (by norm_num)]
  have u : √2 ≤ 1.415 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Sampling.bin,Nat.choose]
  linarith only [u]

theorem value_2_1 :
    0.2501 * (2*√(1:ℝ)) ≤ binLoss 2 (2/3) + binLoss 2 (4/3) := by
  rw [Bin.shortfall (R := 2) (j := 0) (x := 2/3)
    (by decide) (by decide) (by norm_num) (by norm_num),
    Bin.shortfall (R := 2) (j := 1) (x := 4/3) (by decide) (by decide) (by norm_num) (by norm_num)]
  norm_num [Sampling.bin,Nat.choose]

end PolylogExtractors.Shortfall

end

/-! ## The integral allocation away from the last few boundary cases -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real
variable {l R J : ℕ}

theorem sixteen (h : 1 ≤ l) (j : 0 < J) (d : 16*l ≤ R) :
    0.354 ≤ phi R J l * √(l:ℝ) := by
  have r : l < R := by omega
  have x : (l:ℝ)/R ≤ 1/16 := by
    rw [div_le_div_iff₀ (by exact_mod_cast h.trans r.le : (0:ℝ)<R) (by norm_num),one_mul,mul_comm]
    exact_mod_cast d
  exact le_trans (by norm_num) (central_from h j (root_one h) x (by norm_num) (by norm_num) r)

theorem eight (h : 2 ≤ l) (j : 0 < J) (d : 8*l ≤ R) :
    0.354 ≤ phi R J l * √(l:ℝ) := by
  have r : l < R := by omega
  have x : (l:ℝ)/R ≤ 1/8 := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < R by omega) : (0:ℝ)<R)
      (by norm_num),one_mul,mul_comm]
    exact_mod_cast d
  exact le_trans (by norm_num)
    (central_from (by omega : 0 < l) j (root_two h) x (by norm_num) (by norm_num) r)

theorem four (h : 1 ≤ l) (j : 0 < J) (d : 4*l ≤ R) :
    0.2501 ≤ phi R J l * √(l:ℝ) := by
  have r : l < R := by omega
  have x : (l:ℝ)/R ≤ 1/4 := by
    rw [div_le_div_iff₀ (by exact_mod_cast h.trans r.le : (0:ℝ)<R) (by norm_num),one_mul,mul_comm]
    exact_mod_cast d
  exact le_trans (by norm_num) (central_from h j (root_one h) x (by norm_num) (by norm_num) r)

theorem two_large (h : 4 ≤ l) (j : 0 < J) :
    0.2501 ≤ phi (2*l) J l * √(l:ℝ) := by
  have pos : 0 < l := by omega
  have e : (l:ℝ)/((2*l:ℕ):ℝ) = 1/2 := by push_cast; field_simp
  refine le_trans ?_ (equal_mass pos j (2*l))
  have a : 0.642 ≤ (1-(l:ℝ)/((2*l:ℕ):ℝ))*exp (((l:ℝ)/((2*l:ℕ):ℝ))/2) := by
    rw [e,show (1:ℝ)/2/2 = 1/4 by norm_num]
    linarith only [quarter_exp]
  exact le_trans (by norm_num) (central pos (by omega : l < 2*l) (root_four h) (by norm_num) a)

theorem two_small (j : 0 < J) :
    0.2501 ≤ phi 4 J 2 * √2 := by
  have h := equal_mass (show 0 < 2 by decide) j 4
  push_cast at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity),Bin.shortfall (R := 4) (j := 2) (x := 2)
    (by decide) (by decide) (by norm_num) (by norm_num)]
  have u : √2 ≤ 1.415 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Sampling.bin,Nat.choose]
  linarith only [u]

end PolylogExtractors.Shortfall

end

/-! ## Absolute margins at the first and second forbidden bits -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real
variable {q u r : ℕ}

@[expose] def normalized (q u r : ℕ) :=
  phi (2^(q+r)) (2^u) ((2:ℝ)^r) * √((2:ℝ)^r)

theorem split_value {x y l c : ℝ} {R : ℕ} (big : 0 < u)
    (a : 0 ≤ x) (b : 0 ≤ y) (h : 0 < l) (e : x+y = 2*l)
    (v : c*(2*√l) ≤ binLoss R x + binLoss R y) :
    c ≤ phi R (2^u) l * √l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero big.ne'
  rw [pow_succ,mul_two]
  exact ((le_div_iff₀ (by positivity)).mpr v).trans (two_masses (by positivity) a b h e R)

theorem first_bit
    (bad : 4 ≤ q ∨ (q = 3 ∧ (1 ≤ r ∨ 0 < u)) ∨ (q = 2 ∧ 0 < u ∧ r ≤ 1)) :
    0.354 ≤ normalized q u r := by
  unfold normalized
  rcases bad with h|⟨rfl,h|h⟩|⟨rfl,h,e⟩
  · rw [pow_add]
    have a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      sixteen (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^r) (by positivity : 0 < (2:ℕ)^u)
        (Nat.mul_le_mul_right (2^r) a)
  · rw [pow_add]
    have a : (2:ℕ) ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
      eight a (by positivity : 0 < (2:ℕ)^u) (le_refl _)
  · rcases Nat.eq_zero_or_pos r with e|e
    · subst r
      rw [pow_zero]
      exact split_value h (by norm_num) (by norm_num) (by norm_num) (by norm_num) value_8_1
    have a : (2:ℕ) ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e
    rw [pow_add]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
      eight a (by positivity : 0 < (2:ℕ)^u) (le_refl _)
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [pow_zero]
    exact split_value h (by norm_num) (by norm_num) (by norm_num) (by norm_num) value_4_1
  rw [pow_one]
  exact split_value h (by norm_num) (by norm_num) (by norm_num) (by norm_num) value_8_2

theorem second_bit (a : 1 ≤ q) (bad : 2 ≤ q ∨ 0 < u ∨ 1 ≤ r) :
    0.2501 ≤ normalized q u r := by
  unfold normalized
  rw [pow_add]
  by_cases h : 2 ≤ q
  · have g := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      four (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^r) (by positivity : 0 < (2:ℕ)^u)
        (Nat.mul_le_mul_right (2^r) g)
  have e : q = 1 := by omega
  subst q
  rw [pow_one]
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl|rfl|r
  · rw [pow_zero]
    exact split_value (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) value_2_1
  · simp only [pow_one]
    exact two_small (by positivity : 0 < (2:ℕ)^u)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    two_large (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) r) (by positivity : 0 < (2:ℕ)^u)

end PolylogExtractors.Shortfall

end

/-! ## One-sided lower-bound witnesses and forgetting output bits -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real

variable {p : Context} {mode : Mode} {m r j : ℕ} {ε d : ℝ}

@[expose] def attack (p : Context) (mode : Mode) (ε : ℝ)
    (F : Word p.n → Word p.n → Word m) : Prop :=
  ∃ μ ν, ∃ f : Word p.n → Word p.u, Source μ p.k₁ ∧ Source ν p.k₂ ∧
    Observed (fun x (_ : Word p.n) => f x) p.ρ ∧ ε < adv mode μ ν (fun x _ => f x) F

theorem truncate (F : Word p.n → Word p.n → Word m) {l : ℕ} (h : l ≤ m)
    (e : ∀ G : Word p.n → Word p.n → Word l, attack p mode ε G) :
    attack p mode ε F := by
  obtain ⟨c,v⟩ := Urn.head_bits h
  obtain ⟨μ,ν,f,u,w,i,t⟩ := e (fun x y => c (F x y))
  refine ⟨μ,ν,f,u,w,i,t.trans_le ?_⟩
  cases mode
  · exact Urn.shrink _ _ _ _ F c v
  exact Urn.shrink _ _ _ _ F c v

theorem tail_price {u k : ℕ} (g : u+j+24 ≤ k) :
    ((2:ℝ)^u/2^k)*2^j ≤ 1/16777216 := by
  rw [div_mul_eq_mul_div,← pow_add,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact le_trans (le_of_eq (by rw [pow_add _ (u+j) 24]; norm_num :
    (2:ℝ)^(u+j) * 16777216 = 2^(u+j+24)))
    (pow_le_pow_right₀ (by norm_num) g)

theorem price_bound (p : Context) (mode : Mode) (fit : p.u+j+24 ≤ p.small) :
    13*√((2:ℝ)^j) * (2^p.u/2^p.k₁ + if mode = .pair then 1/(2:ℝ)^p.k₂ else 0) *
      √((2:ℝ)^j) < 0.00001 := by
  obtain ⟨a,b⟩ := le_min_iff.mp fit
  have u := tail_price a
  have v := tail_price (show 0+j+24 ≤ p.k₂ by omega)
  rw [pow_zero] at v
  rw [mul_right_comm, mul_assoc 13,← sq,sq_sqrt (by positivity),mul_assoc,mul_comm ((2:ℝ)^j),
    add_mul]
  split <;> linarith only [u,v]

theorem strict (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+j+24 ≤ p.small)
    (bad : d ≤ normalized (p.lack mode) p.u j)
    (threshold : ε * √((2:ℝ)^j) + 0.00001 ≤ d)
    (h : p.length mode j ≤ m) (F : Word p.n → Word p.n → Word m) :
    attack p mode ε F := by
  refine truncate F h fun G => ?_
  obtain ⟨μ,ν,f,u,w,i,t⟩ := profile a b (show p.u+j ≤ p.small by omega) G (mode := mode)
  refine ⟨μ,ν,f,u,w,i,lt_of_lt_of_le ?_ t⟩
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ √((2:ℝ)^j))
  rw [sub_mul]
  unfold normalized at bad
  linarith only [bad,threshold,price_bound p mode fit]

theorem accuracy_sq (h : (2:ℝ)^(r+2)*ε^2 = 1) (t : ℕ) (e : j+t = r) :
    (ε * √((2:ℝ)^j))^2 = 1/2^(t+2) := by
  rw [mul_pow,sq_sqrt (by positivity),eq_div_iff (by positivity),mul_assoc,← pow_add,← add_assoc,
    e,mul_comm,h]

end PolylogExtractors.Shortfall

end
