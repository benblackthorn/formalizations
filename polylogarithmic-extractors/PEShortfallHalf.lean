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

/-- Finite profile for 2^(q+r) trials and 2ᵘ classes at mean 2ʳ, scaled by √(2ʳ). -/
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

/-- Admissible sources and a first-input observation witness error above ε. -/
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

/-! # Support tests on a uniform product -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Finset Urn

variable {n u k l m : ℕ} {D E L B R : Type}
variable [Fintype D] [Fintype E] [Fintype L] [Fintype B] [Fintype R]

omit [Fintype L] [Fintype R] in
private theorem support_test (p : L ↪ R) (f : L → B → Word m)
    (r : 2 * Fintype.card B ≤ 2^m) :
    ∃ T : R → Word m → ℝ, (∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) ∧
      (∀ i j, T (p i) (f i j) = 1) ∧ (∀ i, avg (T (p i)) ≤ 1/2) ∧
      ∀ i, 2 * Fintype.card B < 2^m ∨ ¬ Function.Injective (f i) → avg (T (p i)) < 1/2 := by
  let S (i : L) := univ.image (f i)
  let U := Function.extend p S (fun _ => ∅)
  let T (a : R) (z : Word m) : ℝ := if z ∈ U a then 1 else 0
  have h (i : L) : U (p i) = S i := p.injective.extend_apply _ _ _
  have e (i : L) : avg (T (p i)) = ((S i).card:ℝ) / 2^m := by
    simp [avg,T,h]
  have g (i : L) : (S i).card ≤ Fintype.card B := card_image_le.trans_eq (card_univ)
  refine ⟨T,fun _ _ => by unfold T; split <;> simp,?_,?_,?_⟩
  · intro i j
    exact ite_eq_left (by rw [h];exact mem_image_of_mem _ (mem_univ _))
  · intro i
    rw [e,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (g i)).trans r
  intro i hb
  rw [e,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  suffices h' : 2*(S i).card < 2^m by exact_mod_cast h'
  rcases hb with w|w
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (g i)) w
  have b : (S i).card ≠ Fintype.card B := by
    intro b
    have d := card_image_iff.mp (show (univ.image (f i)).card = univ.card by
      rw [card_univ]; exact b)
    exact w fun _ _ eq => d (mem_univ _) (mem_univ _) eq
  have := g i
  omega

omit [Fintype L] [Fintype R] in
/-- At the extra bit the support test costs at most half on each fiber.
    A single repeated value, or a longer output, makes this strict. -/
theorem missing (p : L ↪ R) (f : L → B → Word m)
    (r : 2 * Fintype.card B ≤ 2^m)
    (bad : ∃ i, 2 * Fintype.card B < 2^m ∨ ¬ Function.Injective (f i)) :
    ∃ T : R → Word m → ℝ, (∀ a z, 0 ≤ T a z ∧ T a z ≤ 1) ∧
      (∀ i j, T (p i) (f i j) = 1) ∧ (∀ i, avg (T (p i)) ≤ 1/2) ∧
      ∃ i, avg (T (p i)) < 1/2 := by
  obtain ⟨T,t,u,v,w⟩ := support_test p f r
  obtain ⟨i,hi⟩ := bad
  exact ⟨T,t,u,v,i,w i hi⟩

private theorem support_bound (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (T : R → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1)
    (a : ∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1) :
    avg (fun b : D × E => 1 - avg (T (g (x b.1) (y b.2)))) ≤
      distance (law x) (law y) (fun _ _ => 1) g F := by
  apply le_trans _ (TV.bounded h)
  let f (a b : Word n) := T (g a b) (F a b) - avg (T (g a b))
  have z : TV.score (law x) (law y) (fun _ _ => 1) g F T =
      avg (fun b : D × E => f (x b.1) (y b.2)) := by
    simp only [TV.score,mul_one,mul_assoc,← mul_sum,Fintype.sum_prod_type,avg]
    rw [law_sum]
    simp_rw [law_sum]
    rw [← sum_div,div_div,Fintype.card_prod,Nat.cast_mul,mul_comm]
    rfl
  rw [z]
  exact le_of_eq (Avg.cong fun b => by unfold f; rw [a])

theorem exceeds (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (T : R → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1)
    (a : ∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1)
    (v : ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2)
    (w : ∃ i j, avg (T (g (x i) (y j))) < 1/2) :
    1/2 < distance (law x) (law y) (fun _ _ => 1) g F := by
  obtain ⟨i,j,l⟩ := w
  refine lt_of_lt_of_le ?_ (support_bound x y g F T h a)
  rw [avg,lt_div_iff₀ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨(i,j)⟩),mul_comm,
    ← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_lt_sum (fun b _ => ?_) ⟨(i,j),mem_univ _,?_⟩
  · linarith only [v b.1 b.2]
  · change 1/2 < 1 - avg (T (g (x i) (y j)))
    linarith only [l]

end Boundary
end PolylogExtractors

end

/-! ## Placing two points in one observation class -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Urn

variable {k n l m u : ℕ}

private theorem pins {D E X : Type} [Fintype D] [Fintype E] [Fintype X]
    (tag : D → E) (i : Function.Injective tag)
    (a : 1 < Fintype.card D) (h : Fintype.card E ≤ Fintype.card X)
    (x y : X) : ∃ (f : E ↪ X) (j k : D), f (tag j) = x ∧ f (tag k) = y := by
  obtain ⟨j,k,r⟩ := Fintype.one_lt_card_iff.mp a
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le h
  let g := b.trans (Equiv.swap (b (tag j)) x).toEmbedding
  have gj : g (tag j) = x := Equiv.swap_apply_left _ _
  by_cases e : x = y
  · exact ⟨g,j,j,gj,gj.trans e⟩
  let p := Equiv.swap (g (tag k)) y
  refine ⟨g.trans p.toEmbedding,j,k,?_,Equiv.swap_apply_left _ _⟩
  change p (g (tag j)) = x
  exact (Equiv.swap_apply_of_ne_of_ne ((g.injective.comp i).ne r)
    (ne_of_eq_of_ne gj e)).trans gj

theorem count (a : u ≤ k) :
    Fintype.card (Word u × Word (k-u)) = 2^k := by
  rw [Fintype.card_prod,TV.card,TV.card,← pow_add,Nat.add_sub_of_le a]

private theorem many (a : 0 < k) : 1 < Fintype.card (Word k) := by
  rw [TV.card]
  exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) a.ne'

theorem first (a : u < k) (b : k ≤ n) (p q : Word n) :
    ∃ (x : Word u × Word (k-u) ↪ Word n) (j j' : Word (k-u)),
      x (0,j) = p ∧ x (0,j') = q := by
  apply pins (fun j => (0,j)) (fun _ _ e => congrArg Prod.snd e) (many (by omega))
  rw [count a.le,TV.card]
  exact Nat.pow_le_pow_right (by decide) b

theorem other (a : 0 < l) (b : l ≤ n) (p q : Word n) :
    ∃ (y : Word l ↪ Word n) (j j' : Word l), y j = p ∧ y j' = q := by
  apply pins id Function.injective_id (many a)
  rw [TV.card,TV.card]
  exact Nat.pow_le_pow_right (by decide) b

/-- Return the class index on the chosen support and zero off it. -/
@[expose] def report (x : Word u × Word k ↪ Word n) : Word n → Word u :=
  Function.extend x Prod.fst (fun _ => 0)

theorem tag (x : Word u × Word k ↪ Word n) (j : Word u × Word k) :
    report x (x j) = j.1 := x.injective.extend_apply _ _ _

theorem inputs (p : Context) (a : p.u < p.k₁)
    (x : Word p.u × Word (p.k₁-p.u) ↪ Word p.n) (y : Word p.k₂ ↪ Word p.n) :
    p.instanceLaw (law x) (law y) (fun b _ => report x b) ∧
      Separate (fun (b _ : Word p.n) => report x b) ∧
      Allowed (fun (b _ : Word p.n) => report x b) 0 := by
  refine ⟨⟨source _ (count a.le),source _ (TV.card _),fun i => ?_⟩,
    Or.inl ⟨report x,fun _ _ => rfl⟩,row_rank⟩
  exact (row_rank (A := report x) (Y := Word p.n) i).mono (Nat.zero_le _)

end Boundary
end PolylogExtractors

end

/-! ## A repeated entry in a disclosed column -/

section

open Classical

namespace PolylogExtractors
namespace Boundary

open Urn

variable {m : ℕ}

/-- The support test uses the disclosed column and a report on the first word. -/
theorem badColumnGiven (p : Context) (v : p.k₁ ≤ p.n) (w : p.k₂ ≤ p.n)
    (e : p.u < p.k₁) (q : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (F : Word p.n → Word p.n → Word m)
    (bad : p.k₁+1 < m+p.u ∨ ¬ ∀ t, Function.Injective (fun s => F s t)) :
    ∃ μ ν, ∃ f : Word p.n → Word p.u, p.instanceLaw μ ν (fun x _ => f x) ∧
      Allowed (fun (x _ : Word p.n) => f x) 0 ∧
      1/2 < distance μ ν (fun _ _ => 1) (fun x y => (y,f x)) F := by
  obtain ⟨s,s',t,h,g⟩ :
      ∃ s s' t, F s t = F s' t ∧ (p.k₁+1 < m+p.u ∨ s ≠ s') := by
    rcases bad with b | b
    · exact ⟨0,0,0,rfl,.inl b⟩
    simp only [Function.Injective] at b
    push Not at b
    obtain ⟨t,a,b,h,r⟩ := b
    exact ⟨a,b,t,h,.inr r⟩
  obtain ⟨x,i,i',r,r'⟩ := first e v s s'
  obtain ⟨y,j,_,l,_⟩ := other q w t t
  let f (a : Word p.k₂ × Word p.u) (b : Word (p.k₁-p.u)) := F (x (a.2,b)) (y a.1)
  have N : 2 * Fintype.card (Word (p.k₁-p.u)) = 2 ^ (p.k₁-p.u+1) := by
    rw [TV.card,pow_succ']
  have h₁ : 2 * Fintype.card (Word (p.k₁-p.u)) ≤ 2^m := by
    rw [N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 * Fintype.card (Word (p.k₁-p.u)) < 2^m ∨ ¬ Function.Injective (f (j,0)) := by
    rcases g with a|a
    · rw [N]
      exact Or.inl (Nat.pow_lt_pow_right (by decide) (by omega))
    refine Or.inr fun inj => a ?_
    have d : i = i' := inj (by simp only [f,r,r',l]; exact h)
    rw [← r,← r',d]
  let π := y.prodMap (Function.Embedding.refl (Word p.u))
  obtain ⟨T,t₀,h₃,h₄,a,h₅⟩ := missing π f h₁ ⟨(j,0),h₂⟩
  obtain ⟨α,_,γ⟩ := inputs p e x y
  refine ⟨_,_,report x,α,γ,?_⟩
  apply exceeds x y _ _ T t₀
  · intro b c
    simp only [tag]
    exact h₃ (c,b.1) b.2
  · intro b c
    simp only [tag]
    exact h₄ (c,b.1)
  · refine ⟨(a.2,0),a.1,?_⟩
    simp only [tag]
    exact h₅

theorem badColumn (p : Context) (v : p.k₁ ≤ p.n) (w : p.k₂ ≤ p.n)
    (e : p.u < p.k₁) (q : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (F : Word p.n → Word p.n → Word m)
    (bad : p.k₁+1 < m+p.u ∨ ¬ ∀ t, Function.Injective (fun s => F s t)) :
    ∃ μ ν A, p.instanceLaw μ ν A ∧ Separate A ∧ Allowed A 0 ∧
      1/2 < error .sum μ ν A F := by
  obtain ⟨μ,ν,f,h,r,d⟩ := badColumnGiven p v w e q z F bad
  exact ⟨μ,ν,fun x _ => f x,h,Or.inl ⟨f,fun _ _ => rfl⟩,r,d.trans_le (le_max_right _ _)⟩

end Boundary
end PolylogExtractors

end

/-! ## A support test with an optional strict witness -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn Boundary

variable {n m : ℕ} {D E L B R : Type} [Fintype D] [Fintype E] [Fintype L] [Fintype B] [Fintype R]

theorem at_least [Nonempty D] [Nonempty E] (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (T : R → Word m → ℝ) (h : ∀ a z, 0 ≤ T a z ∧ T a z ≤ 1)
    (a : ∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1)
    (v : ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2) :
    1/2 ≤ distance (law x) (law y) (fun _ _ => 1) g F := by
  apply le_trans _ (Boundary.support_bound x y g F T h a)
  exact Avg.ge fun b => by linarith only [v b.1 b.2]

omit [Fintype L] in
theorem by_support [Nonempty D] [Nonempty E] {ε : ℝ} (x : D ↪ Word n) (y : E ↪ Word n)
    (g : Word n → Word n → R) (F : Word n → Word n → Word m)
    (p : L ↪ R) (f : L → B → Word m) (r : 2 * Fintype.card B ≤ 2^m)
    (col : ∀ i j, ∃ w k, g (x i) (y j) = p w ∧ F (x i) (y j) = f w k)
    (onto : ∀ w, ∃ i j, g (x i) (y j) = p w) (lo : ε ≤ 1/2)
    (bad : ε = 1/2 → ∃ i, 2 * Fintype.card B < 2^m ∨ ¬ Function.Injective (f i)) :
    ε < distance (law x) (law y) (fun _ _ => 1) g F := by
  obtain ⟨T,t,u,v,strictAt⟩ := Boundary.support_test p f r
  have transfer :
      (∀ i j, T (g (x i) (y j)) (F (x i) (y j)) = 1) ∧
      ∀ i j, avg (T (g (x i) (y j))) ≤ 1/2 := by
    constructor <;> intro i j <;> obtain ⟨w,k,a,b⟩ := col i j
    · rw [a,b,u]
    rw [a]; exact v w
  rcases lo.eq_or_lt with h|h
  · obtain ⟨i,hi⟩ := bad h
    obtain ⟨j,k,e⟩ := onto i
    exact h.trans_lt (exceeds x y g F T t transfer.1 transfer.2 ⟨j,k,e.symm ▸ strictAt i hi⟩)
  exact h.trans_le (at_least x y g F T t transfer.1 transfer.2)

end PolylogExtractors.Shortfall

end

/-! ## The support obstruction with each relevant disclosure -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn Boundary
variable {p : Context} {m : ℕ} {ε : ℝ}

theorem too_large_pair (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (u : p.u < p.k₁) (v : 0 < p.k₂) (z : p.k₁+p.k₂+1 ≤ m+p.u)
    (lo : ε ≤ 1/2) (bad : ε = 1/2 → p.k₁+p.k₂+1 < m+p.u ∨ m < p.n+p.n)
    (F : Word p.n → Word p.n → Word m) : attack p .pair ε F := by
  obtain ⟨s,t,s',t',h,g⟩ :
      ∃ s t s' t', F s t = F s' t' ∧
        (ε = 1/2 → p.k₁+p.k₂+1 < m+p.u ∨ (s,t) ≠ (s',t')) := by
    by_cases e : m < p.n+p.n
    · have r : ¬ Function.Injective (Function.uncurry F) := by
        intro w
        have k := Fintype.card_le_of_injective _ w
        rw [Fintype.card_prod,TV.card,TV.card,← pow_add] at k
        exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) e).not_ge k
      unfold Function.Injective at r
      push Not at r
      obtain ⟨x,y,e,n⟩ := r
      exact ⟨x.1,x.2,y.1,y.2,e,fun _ => .inr n⟩
    exact ⟨0,0,0,0,rfl,fun w => .inl ((bad w).resolve_right e)⟩
  obtain ⟨x,i,i',r,r'⟩ := first u a s s'
  obtain ⟨y,j,j',l,l'⟩ := Boundary.other v b t t'
  let f (a : Word p.u) (b : Word (p.k₁-p.u) × Word p.k₂) := F (x (a,b.1)) (y b.2)
  have N : 2 * Fintype.card (Word (p.k₁-p.u) × Word p.k₂) =
      2 ^ (p.k₁-p.u+p.k₂+1) := by rw [Fintype.card_prod,TV.card,TV.card,← pow_add,pow_succ']
  obtain ⟨α,_,_⟩ := inputs p u x y
  refine ⟨law x,law y,Boundary.report x,α.1,α.2.1,seen _ _,?_⟩
  apply by_support x y (fun a _ => Boundary.report x a) F (Function.Embedding.refl _) f
    (by rw [N]; exact Nat.pow_le_pow_right (by decide) (by omega)) _ _ lo
  · intro e
    refine ⟨0,?_⟩
    rcases g e with gt|ne
    · rw [N]
      exact .inl (Nat.pow_lt_pow_right (by decide) (by omega))
    refine .inr fun inj => ne ?_
    have d : (i,j) = (i',j') := inj (by simp only [f,r,r',l,l']; exact h)
    exact (show (s,t) = (x (0,i),y j) by rw [r,l]).trans
      ((congrArg (fun z => (x (0,z.1), y z.2)) d).trans (by simp only [r',l']))
  · exact fun d k => ⟨d.1,(d.2,k),Boundary.tag x d,rfl⟩
  exact fun w => ⟨(w,0),0,Boundary.tag x _⟩

theorem too_large_sum (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (u : p.u < p.k₁) (v : 0 < p.k₂) (z : p.k₁+1 ≤ m+p.u)
    (lo : ε ≤ 1/2) (bad : ε = 1/2 → p.k₁+1 < m+p.u ∨ m < p.n)
    (F : Word p.n → Word p.n → Word m) : attack p .sum ε F := by
  rcases lo.eq_or_lt with h|h
  · have d : p.k₁+1 < m+p.u ∨ ¬ ∀ y, Function.Injective (fun x => F x y) := by
      rcases bad h with w|w
      · exact .inl w
      refine .inr fun inj => ?_
      have t := Fintype.card_le_of_injective _ (inj 0)
      rw [TV.card,TV.card] at t
      exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) w).not_ge t
    obtain ⟨μ,ν,f,s,_,l⟩ := badColumnGiven p a b u v z F d
    exact ⟨μ,ν,f,s.1,s.2.1,seen _ _,h.trans_lt l⟩
  obtain ⟨x,_⟩ := first u a 0 0
  obtain ⟨y,_⟩ := Boundary.other v b 0 0
  let f (a : Word p.k₂ × Word p.u) (i : Word (p.k₁-p.u)) := F (x (a.2,i)) (y a.1)
  obtain ⟨α,_,_⟩ := inputs p u x y
  refine ⟨law x,law y,Boundary.report x,α.1,α.2.1,seen _ _,?_⟩
  apply by_support x y (fun a b => (b,Boundary.report x a)) F (y.prodMap (.refl _)) f
    (by rw [TV.card,← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)) _ _ lo
  · exact fun w => (h.ne w).elim
  · exact fun d k => ⟨(k,d.1),d.2,Prod.ext rfl (Boundary.tag x d),rfl⟩
  exact fun w => ⟨(w.2,0),w.1,Prod.ext rfl (Boundary.tag x _)⟩

end PolylogExtractors.Shortfall

end
