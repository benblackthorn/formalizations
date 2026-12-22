module

public import PEChangeCurveExponential
import PEChangeCurveWinning

public section
noncomputable section

/-! # A one-atom lower certificate with a strict gap at half -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

/-- For `θ,μ > 0`, the zero-count event gives the mixture cost lower bound `1-θ + θ*z*exp (-z)/μ`
at `z = min 1 μ`. -/
@[expose] def barrier (θ μ : ℝ) :=
  1-θ + min 1 μ * θ * Real.exp (-(min 1 μ)) / μ

theorem barrier_le (k : 0 < Λ) (p : 0 < θ) (t : ℕ) :
    barrier θ (Λ/θ^(t+1)) ≤ cost t Λ θ := by
  let z := min 1 (Λ/θ^(t+1))
  have h : 0 < z := lt_min zero_lt_one (by positivity)
  have e := Tail.test_le h 0 θ
  simp [Tail.test,Tail.cdf,pois] at e
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (le_trans ?_ (single_le p.le h.le (min_le_right _ _))) (by positivity))
  change z*θ*Real.exp (-z) ≤ z * (excess θ z - (1-θ))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e]) h.le

private theorem light_cell (h : 0 < μ) (l : μ ≤ 1)
    (g : 0 < θ) (w : θ*(1-Real.exp (-μ)) ≥ 1/2) (s : ℕ) :
    (s:ℝ)+2 < (2*θ)^(s+2)*μ := by
  have r : 1/3 < Real.exp (-μ) := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr (neg_le_neg l))
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr Real.exp_one_lt_three
  have y : 3/2 < 2*θ := by linarith only [w,mul_lt_mul_of_pos_left r g]
  have b := one_add_mul_le_pow (show -2 ≤ 2*θ-1 by linarith) s
  rw [add_sub_cancel] at b
  have e : 2 < (2*θ)^2*μ := by
    have d := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) w 2
    have a := mul_lt_mul_of_pos_left (missing_sq h l) (sq_pos_of_pos g)
    linarith only [a,d]
  rw [pow_add,mul_assoc]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left e (by positivity))
  linarith only [b,mul_le_mul_of_nonneg_left y.le (Nat.cast_nonneg s)]

theorem barrier_gt (h : 0 < μ) (g : 0 < θ) (q : 0 < t)
    (v : (2*θ)^(t+1)*μ ≤ (t:ℝ)+1) : 1/2 < barrier θ μ := by
  by_contra! w
  rw [barrier] at w
  rcases le_total 1 μ with u | u
  · rw [min_eq_left u,one_mul] at w
    have r := (div_le_iff₀ h).mp (le_sub_left_of_add_le w)
    have b := slope_gap t (show 0 < 2*θ by positivity)
    rw [show t+2 = t+1+1 by rfl,pow_succ _ (t+1)] at b
    have m : 0 < 2*θ-1 := by
      linarith [div_pos (mul_pos g (Real.exp_pos (-1))) h]
    linarith only [b,mul_le_mul_of_nonneg_right v m.le,
      mul_le_mul_of_nonneg_left r (pow_pos (show 0 < 2*θ by positivity) (t+1)).le]
  · rw [min_eq_right u,mul_assoc,mul_div_cancel_left₀ _ h.ne'] at w
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
    have a := light_cell h u g (by linarith only [w]) s
    push_cast at v
    exact a.not_ge (v.trans (by ring_nf; exact le_rfl))

end PolylogExtractors.ChangeCurve

end

/-! ## The losing side of the half-error residue test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem half_lt_limit (h : 0 < Λ) (r : 0 < t)
    (e : 2^(t+1)*Λ ≤ (t:ℝ)+1) : 1/2 < limitValue t Λ := by
  let f := fun θ : ℝ => barrier θ (Λ/θ^(t+1))
  have c : ContinuousOn f (Set.Icc (1/4) 1) := by
    intro θ u
    have p : 0 < θ := lt_of_lt_of_le (by norm_num) u.1
    apply ContinuousAt.continuousWithinAt
    unfold f barrier
    fun_prop (disch := positivity)
  obtain ⟨θ,u,m⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num)) c
  have p : 0 < θ := lt_of_lt_of_le (by norm_num) u.1
  have b : 1/2 < f θ := by
    apply barrier_gt (by positivity) p r
    rwa [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos p _).ne']
  apply lt_of_lt_of_le (lt_min (by norm_num : (1:ℝ)/2 < 3/4) b)
  refine le_csInf ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨x,⟨hx,l⟩,rfl⟩
  rcases le_total x (1/4) with a|a
  · exact (min_le_left _ _).trans (le_trans (by linarith only [a]) (cost_range t h hx).1)
  · exact (min_le_right _ _).trans ((m ⟨a,l⟩).trans (barrier_le h hx t))

theorem half_lt_residue (h : 0 < t) (r : ℕ) (bad : 2^r < t+2) :
    1/2 < limitValue t (2^r/2^(t+1)) := by
  refine half_lt_limit (by positivity) h ?_
  rw [mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast (show 2^r ≤ t+1 by omega)

end PolylogExtractors.ChangeCurve

end

/-! ## Exact division of the limiting curve at half error -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

theorem residue_lt_half {r : ℕ} (h : 0 < t) (q : r ≤ t) (w : t+2 ≤ 2^r) :
    limitValue t (2^r/2^(t+1)) < 1/2 := by
  have strong : t+2 ≤ 2^t := w.trans (Nat.pow_le_pow_right (by decide) q)
  rcases eq_or_ne t 1 with a|a
  · subst t
    norm_num at strong
  rcases eq_or_ne t 2 with b|b
  · subst t
    have z : r = 2 := by
      by_contra c
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by omega)
      omega
    subst r
    apply winning (θ := 5/8) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => deficit_five (by norm_num) le_rfl)
    norm_num
  have y : 3 ≤ r := by
    by_contra! d
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2 by omega)
    omega
  have f := Nat.pow_le_pow_right (by decide : 0 < 2) y
  exact winning_large (s := max t 6) (le_max_right _ _) (le_max_left _ _)
    (by exact_mod_cast (show max t 6 + 2 ≤ 2^r by omega))

end PolylogExtractors.ChangeCurve

end

/-! ## The half-error length obstruction for arbitrary maps -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

variable {p : Case} {mode : Mode} {F : p.Map} {r R w ε Λ : ℝ} {H : ℕ}
open ListCase

theorem protects.shorten (u : p.protects mode F r) {m : ℕ} (h : m ≤ p.l) :
    ∃ G, protects {p with l := m} mode G r := by
  obtain ⟨e,a⟩ := Urn.head_bits h
  refine ⟨e ∘ F,?_⟩
  intro μ ν b d A ha f g
  exact (max_le_max (shorter mode F f g e a μ ν (fun x _ => x) A)
    (shorter mode F f g e a μ ν (fun _ y => y) A)).trans (u μ ν b d A ha f g)

theorem excludes {t : ℕ} (k : 0 < Λ) (z : 1/2 < limitValue t Λ) :
    ∃ C : ℕ, ∀ (p : Case), p.Valid → p.t = t → p.ratio = Λ → C*p.P ≤ p.k →
      ∀ mode F, ¬ p.protects mode F (1/2) := by
  obtain ⟨U,h⟩ := optimum_lower t k (show 0 < (limitValue t Λ-1/2)/2 by linarith)
  obtain ⟨C,c⟩ := length_lower t U Λ
  refine ⟨C,?_⟩
  intro p g a e b mode F d
  obtain ⟨i,j⟩ := c p g a e b
  linarith only [z,h p mode g a e i j,optimum_le g d]

theorem ratio_at {r m d : ℕ} (z : p.k = p.obs + m*(p.t+1)+r) :
    ratio {p with l := m+d} = 2^r/(2^d)^(p.t+1) := by
  simp only [ratio]
  rw [z,pow_add,pow_add,pow_mul,pow_add _ m d,mul_pow]
  field_simp

theorem half_converse {t r : ℕ} (h : 0 < t) (q : r ≤ t) :
    ∃ C : ℕ, ∀ (p : Case) (m : ℕ), p.Valid → p.t = t →
      p.k = p.obs + m*(t+1)+r → C*p.P ≤ p.k →
      ∀ mode F, p.protects mode F (1/2) → p.l ≤ m + if t+2 ≤ 2^r then 1 else 0 := by
  let d := if t+2 ≤ 2^r then 1 else 0
  let a : ℝ := 2^r/(2^(d+1))^(t+1)
  have k : 0 < a := by unfold a; positivity
  have u : 1/2 < limitValue t a := by
    by_cases e : t+2 ≤ 2^r
    · apply half_lt_limit k h
      simp only [a,d,ite_eq_left e]
      rw [← mul_div_assoc,← pow_add,← pow_mul]
      apply le_trans _ (by linarith : (1:ℝ) ≤ t+1)
      exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))
    simpa [a,d,e] using half_lt_residue h r (lt_of_not_ge e)
  obtain ⟨C,c⟩ := excludes k u
  refine ⟨C,?_⟩
  intro p m g e z b mode F v
  change p.l ≤ m + d
  by_contra! w
  obtain ⟨G,v'⟩ := v.shorten (m := m+(d+1)) (by omega)
  apply c {p with l := m+(d+1)} g e _ b mode G v'
  subst t
  exact ratio_at z

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Strictly beating half error at the selected length -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {r t : ℕ} {Λ : ℝ}

theorem base_win (h : 0 < t) (p : 1 ≤ Λ) : limitValue t Λ < 1/2 := by
  have l : 0 < Λ := by linarith
  have z : 0 < Λ/(5/8)^(t+1) := by positivity
  have f := hull_uniform z.le (fun _ => deficit_five (by norm_num : (0:ℝ) ≤ 5/8) le_rfl)
  refine lt_of_le_of_lt (inf_le t l (by norm_num : (0:ℝ) < 5/8) (by norm_num)) ?_
  unfold cost
  dsimp only
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ z]
  refine f.trans_lt ?_
  rw [← mul_div_assoc _ Λ,lt_div_iff₀ (by positivity)]
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num)
    (by omega : 2 ≤ t+1)
  linarith only [b,p]

/-- Extra output bit at error one half exactly when `2^r ≥ t+2`. -/
@[expose] def bonus (t r : ℕ) := if t+2 ≤ 2^r then 1 else 0

theorem half_win (h : 0 < t) (u : r ≤ t) :
    limitValue t (2^r/(2^bonus t r)^(t+1)) < 1/2 := by
  by_cases e : t+2 ≤ 2^r
  · simpa [bonus,e] using residue_lt_half h u e
  simpa [bonus,e] using base_win h (one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2))

end PolylogExtractors.ChangeCurve

end

/-! ## The exact maximum length for either disclosure model -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

theorem Engine.half_fixed (H : Engine) {t r : ℕ} (h : 0 < t) (u : r ≤ t) :
    ∃ B : ℕ, ∀ (p : Case) (m : ℕ), p.Valid → p.t = t →
      p.k = p.obs + m*(t+1)+r → p.enough B →
      ∀ b, Exact H.admits H.run p (m+bonus t r) b := by
  let Λ : ℝ := 2^r/(2^bonus t r)^(t+1)
  have k : 0 < Λ := by unfold Λ; positivity
  have v : limitValue t Λ < 1/2 := half_win h u
  obtain ⟨A,w⟩ := H.bound t k (sub_pos.mpr v)
  obtain ⟨C,c⟩ := Case.half_converse h u
  refine ⟨A+C,?_⟩
  intro p m g e l f b
  let q := {p with l := m+bonus t r}
  have a : q.ratio = Λ := by
    subst t
    exact Case.ratio_at l
  obtain ⟨i,j⟩ := w q b g e a (f.weaken (Nat.le_add_right A C))
  refine ⟨i,j.weaken ?_,c p m g e l (f.weaken (Nat.le_add_left C A)).linear b⟩
  linarith

theorem Engine.half (H : Engine) {t : ℕ} (h : 0 < t) :
    ∃ B : ℕ, ∀ (p : Case) (m r : ℕ), p.Valid → p.t = t → r ≤ t →
      p.k = p.obs + m*(t+1)+r → p.enough B →
      ∀ b, Exact H.admits H.run p (m+bonus t r) b := by
  choose B w using fun i : Fin (t+1) => H.half_fixed h (Nat.le_of_lt_succ i.isLt)
  refine ⟨∑ i, B i,?_⟩
  intro p m r g e j l f b
  let i : Fin (t+1) := ⟨r,by omega⟩
  exact w i p m g e l (f.weaken (single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ i))) b

theorem half_attained :
    ∃ (D : Mode → Case → Prop) (G : (b : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ t : ℕ, 0 < t →
      ∃ B : ℕ, ∀ (p : Case) (m r : ℕ), p.Valid → p.t = t → r ≤ t →
        p.k = p.obs + m*(t+1)+r →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
        ∀ b, Exact D G p (m + if t+2 ≤ 2^r then 1 else 0) b := by
  obtain ⟨H⟩ := Engine.available
  exact ⟨H.admits,H.run,H.program,fun _ => H.half⟩

end PolylogExtractors.ChangeCurve

end

/-! ## Conditioning only the disclosed coordinate -/

section

namespace PolylogExtractors.Dense
open Finset Classical

variable {m k a n h : ℕ} {I : Type} [Fintype I] {ε : ℝ}

theorem full (h : k ≤ m) : Source (flat (univ : Finset (Word m))) k := by
  apply from_flat
  simpa [Word,ZMod.card] using (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem by_part (c : Word m → I) (F : Word m → ℝ)
    (hc : Fintype.card I * 2^(k+a) ≤ 2^m) (hw : Weight F) (he : 0 ≤ ε)
    (H : ∀ i η, Source η k → (∀ y, η y ≠ 0 → c y = i) → |∑ y, η y * F y| ≤ ε) :
    |avg F| ≤ ε+1/(2:ℝ)^a := by
  let S (i : I) := univ.filter fun y => c y = i
  have bound (i : I) : |∑ y ∈ S i, F y| ≤ ε*(S i).card+2^k := by
    by_cases g : 2^k ≤ (S i).card
    · have l : 0 < ((S i).card:ℝ) :=
        (pow_pos (by norm_num : (0:ℝ) < 2) k).trans_le (by exact_mod_cast g)
      have q := H i _ (from_flat g) (fun y hy => by
        by_contra h
        exact hy (by simp [flat,S,h]))
      rw [flat_sum,abs_div,abs_of_pos l,div_le_iff₀ l] at q
      exact q.trans (le_add_of_nonneg_right (by positivity))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hw y).trans ?_)
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast (le_of_not_ge g) : ((S i).card:ℝ) ≤ 2^k)
      (le_add_of_nonneg_left (by positivity))
  have total : ∑ i, ((S i).card:ℝ) = 2^m := by
    simpa only [S,sum_const,nsmul_eq_mul,mul_one,card_univ,TV.card_real]
      using sum_fiberwise univ c (fun _ => (1:ℝ))
  rw [avg,TV.card_real,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m),
    div_le_iff₀ (by positivity),← sum_fiberwise univ c]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bound i).trans ?_)
  rw [sum_add_distrib,← mul_sum,total,sum_const,nsmul_eq_mul,card_univ,add_mul]
  apply add_le_add le_rfl
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact_mod_cast hc

end PolylogExtractors.Dense

end

/-! ## Fourier expansion with one centered output -/

section

namespace PolylogExtractors.Dense.Spectrum
open Finset Classical

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

/-- Tuple of `d`-bit words indexed by `J` for the product Fourier expansion. -/
abbrev Vec (J : Type) (d : ℕ) := Mosaic.Row J d

/-- Walsh character of a tuple obtained by multiplying the coordinate characters. -/
@[expose] def ψ (ξ z : Vec J d) := ∏ i, phase (ξ i) (z i)
/-- Fourier coefficient at `ξ` normalized by the uniform measure on tuples. -/
@[expose] def coef (T : Vec J d → ℝ) (ξ : Vec J d) := avg fun z => T z * ψ ξ z

omit [DecidableEq J] in
theorem abs_phase (ξ z : Vec J d) : |ψ ξ z| = 1 := by
  simp [ψ,abs_prod,Fourier.abs_phase]

theorem weight {T : Vec J d → ℝ} (h : Weight T) : Weight (coef T) := by
  intro ξ
  refine (Avg.abs_le _).trans (Avg.le fun z => ?_)
  rw [abs_mul,abs_phase,mul_one];exact h _

theorem orth (z w : Vec J d) :
    ∑ ξ, ψ ξ z * ψ ξ w = Fintype.card (Vec J d)*(if z=w then (1:ℝ) else 0) := by
  have h := Fintype.prod_sum (fun (i : J) (x : Word d) => phase x (z i) * phase x (w i))
  simp only [Fourier.orth, prod_mul_distrib, Fintype.prod_boole, prod_const,card_univ] at h
  rw [Fintype.card_fun,Nat.cast_pow]
  simpa only [ψ,funext_iff] using h.symm

theorem inversion (T : Vec J d → ℝ) (z : Vec J d) :
    T z = ∑ ξ, coef T ξ * ψ ξ z := by
  unfold coef
  simp only [avg,div_mul_eq_mul_div,← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,orth]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ↓reduceIte]
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast (Fintype.card_pos (α:=Vec J d)).ne')]

theorem update (j : J) (ξ z : Vec J d) (w : Word d) :
    ψ ξ (Function.update z j w) =
      (∏ i ∈ univ.erase j, phase (ξ i) (z i)) * phase (ξ j) w := by
  rw [ψ,← prod_erase_mul _ _ (mem_univ j), Function.update_self]
  exact congrArg (· * phase (ξ j) w) (prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (mem_erase.mp hi).1])

theorem updated (j : J) (ξ z : Vec J d) :
    (avg fun w => ψ ξ (Function.update z j w)) =
      if ξ j = 0 then ψ ξ z else 0 := by
  simp only [update]
  rw [Avg.cmul,avg,Fourier.sum_word]
  rw [ψ,← prod_erase_mul _ _ (mem_univ j)]
  split
  · rename_i h
    rw [div_self (by exact_mod_cast (Fintype.card_pos (α:=Word d)).ne'),h]
    simp [phase,sign]
  · simp

theorem centered (T : Vec J d → ℝ) (j : J) (z : Vec J d) :
    T z - (avg fun w => T (Function.update z j w)) =
      ∑ ξ, if ξ j = 0 then 0 else coef T ξ * ψ ξ z := by
  rw [inversion T z]
  have e := Avg.cong fun w => inversion T (Function.update z j w)
  rw [e, Avg.sum,← sum_sub_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [Avg.cmul,updated]
  split <;> simp

end PolylogExtractors.Dense.Spectrum

end
