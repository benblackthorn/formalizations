module

public import PEChangeConverseAttack

public section
noncomputable section

/-! # Actual column size and its Poisson mean -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

variable {p : Case} {mode : Mode} {F : p.Map} {r R w ε Λ : ℝ} {H : ℕ}

/-- Size of a flat source at the entropy threshold, viewed as a real. -/
@[expose] def K (p : Case) : ℝ := 2^p.k
/-- Number of labels combining the observation with `t` letters from a maximal image. -/
@[expose] def J (p : Case) (mode : Mode) (F : p.Map) : ℕ := 2^p.obs * (letters mode F)^p.t
/-- Fraction of available words attained on the sums or a largest column. -/
@[expose] def share (p : Case) (mode : Mode) (F : p.Map) : ℝ := letters mode F / (2:ℝ)^p.l
/-- Mean count per label and output letter in the converse construction. -/
@[expose] def mean (p : Case) (mode : Mode) (F : p.Map) : ℝ :=
  p.ratio / (p.share mode F)^(p.t+1)

theorem fraction (p : Case) (mode : Mode) (F : p.Map) :
    0 < p.share mode F ∧ p.share mode F ≤ 1 := letter_fraction mode F

theorem density (p : Case) (mode : Mode) (F : p.Map) :
    p.ratio ≤ p.mean mode F := le_div_self (Mesh.ratio_pos p).le
      (pow_pos (p.fraction mode F).1 _)
      (pow_le_one₀ (p.fraction mode F).1.le (p.fraction mode F).2)

theorem accounting (p : Case) (mode : Mode) (F : p.Map) :
    (letters mode F:ℝ)*p.J mode F*p.mean mode F = p.K := by
  have := (Labels.size mode F).1
  unfold K J mean ratio share
  push_cast
  rw [div_pow,pow_succ (letters mode F:ℝ)]
  field_simp

theorem protects.attack (b : p.protects mode F r)
    {s : Finset (Word p.n)} (e : s.card = 2^p.k)
    {j : ℕ} (a : j ≤ p.J mode F) (v : Score mode F s j (p.K*w)) :
    w - p.t / (2:ℝ)^p.n ≤ r := by
  have t : p.K = (s.card:ℝ) := by simp [K,e]
  rw [t] at v
  obtain ⟨μ,ν,hμ,hν,A,_,f,y,d⟩ :=
    Score.attack (u := p.obs) (t := p.t) e v a
  exact d.trans (b μ ν hμ hν _ (Shortfall.seen A _) f (fun _ _ => y))

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Uniform finite converse for any choice of image -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

variable {p : Case} {mode : Mode} {F : p.Map} {r R w ε Λ : ℝ} {H : ℕ}

theorem slots (g : p.Valid) (mode : Mode) (F : p.Map) :
    letters mode F ≤ p.J mode F :=
  (Nat.le_self_pow (Nat.ne_of_gt g.2.2) _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem protects.holes (b : p.protects mode F r) (g : p.Valid) :
    1-p.share mode F - p.t/(2:ℝ)^p.n ≤ r := by
  obtain ⟨s,e⟩ := Labels.word_support g.2.1
  have j := (Labels.size mode F).1.trans_le (slots g mode F)
  apply b.attack e j
  have d : p.K = (s.card:ℝ) := by simp [K,e]
  rw [d]
  exact Score.reserve mode F s

theorem protects.test (b : p.protects mode F r) (g : p.Valid) (h : 0 < H)
    (m : H^3 ≤ letters mode F) (e : R ∈ values (p.share mode F) (p.mean mode F)) :
    1-p.share mode F + R/p.mean mode F - (4+8/p.mean mode F)/H -
      p.t/(2:ℝ)^p.n ≤ r := by
  obtain ⟨s,i⟩ := Labels.word_support g.2.1
  have k : (s.card:ℝ) = p.K := by simp [K,i]
  have z := (Score.mixture mode F h (m.trans (slots g mode F))
    ((Nat.pow_le_pow_right h (by decide : 2 ≤ 3)).trans m) s k (p.accounting mode F) e)
  apply b.attack i le_rfl
  refine z.weaken le_rfl (le_of_eq ?_)
  have d := (Mesh.ratio_pos p).trans_le (p.density mode F)
  change p.K * (1-p.share mode F + R/p.mean mode F - (4+8/p.mean mode F)/H) =
    p.K * (1-p.share mode F)+ (letters mode F:ℝ)*p.J mode F*R -
      2*((2*p.K+4*(letters mode F:ℝ)*p.J mode F)/H)
  rw [← p.accounting mode F]
  field_simp
  ring

theorem protects.majorant (b : p.protects mode F r) (g : p.Valid) (h : 0 < H)
    (m : H^3 ≤ letters mode F) :
    cost p.t p.ratio (p.share mode F) ≤ r + p.t/(2:ℝ)^p.n + (4+8/p.ratio)/H := by
  have d := (Mesh.ratio_pos p).trans_le (p.density mode F)
  let θ := p.share mode F
  let μ := p.mean mode F
  have u := div_le_div_of_nonneg_right
    (add_le_add (le_refl (4:ℝ))
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) (Mesh.ratio_pos p) (p.density mode F)))
    (Nat.cast_nonneg (α := ℝ) H)
  change 1-θ + hull θ μ/μ ≤ _
  refine le_trans ?_ (add_le_add le_rfl u)
  rw [← le_sub_iff_add_le',div_le_iff₀ d]
  apply csSup_le ⟨0,values_zero θ d.le⟩
  intro w e
  apply (div_le_iff₀ d).mp
  have f := b.test g h m e
  unfold θ
  linarith only [f]

end PolylogExtractors.ChangeCurve.Case

end

/-! ## A finite lower bound independent of the column fraction -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

variable {p : Case} {mode : Mode} {F : p.Map} {r R w ε Λ : ℝ} {H : ℕ}

theorem protects.finite (b : p.protects mode F r) (g : p.Valid)
    (h : 0 < H) (l : H^4 ≤ 2^p.l) :
    limitValue p.t p.ratio ≤ r + p.t/(2:ℝ)^p.n + (4+8/p.ratio)/H := by
  rcases le_total (H^3) (letters mode F) with m|m
  · have s := p.fraction mode F
    exact (inf_le p.t (Mesh.ratio_pos p) s.1 s.2).trans (b.majorant g h m)
  have u : p.share mode F ≤ 1/(H:ℝ) := by
    rw [share,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have v := (Nat.mul_le_mul_right H m).trans ((pow_succ H 3).ge.trans l)
    exact_mod_cast v
  have d := div_le_div_of_nonneg_right
    (show (1:ℝ) ≤ 4+8/p.ratio by
      have := (Mesh.ratio_pos p)
      linarith only [show 0 < 8/p.ratio by positivity]) (Nat.cast_nonneg (α := ℝ) H)
  linarith only [limit_le p.t (Mesh.ratio_pos p),b.holes g,u,d]

private theorem tv_bdd {n l k : ℕ} {I : Type} [Fintype I] {μ ν : Word n → ℝ}
    (u : Source μ k) (v : Source ν k) (f : Word n → Word n → I)
    (G : Word n → Word n → Word l) :
    distance μ ν (fun _ _ => 1) f G ≤ 1 := by
  obtain ⟨T,b,e⟩ := TV.optimal μ ν (fun _ _ => 1) f G
  rw [← e,TV.score]
  apply le_trans (b := ∑ x, ∑ y, μ x * ν y)
  · apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rw [mul_one]
    exact mul_le_of_le_one_right (mul_nonneg (u.1 x) (v.1 y))
      ((sub_le_self _ (Avg.nonneg fun i => (b _ i).1)).trans (b _ _).2)
  simp only [← mul_sum,v.2.1,mul_one,u.2.1,le_refl]

theorem protects_all (p : Case) (mode : Mode) (F : p.Map) : p.protects mode F 1 := by
  intro μ ν a b _ _ _ _
  exact max_le (tv_bdd a b _ _) (tv_bdd a b _ _)

theorem optimum_finite (g : p.Valid) (mode : Mode) (h : 0 < H) (l : H^4 ≤ 2^p.l) :
    limitValue p.t p.ratio ≤ p.optimum mode + p.t/(2:ℝ)^p.n + (4+8/p.ratio)/H := by
  rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
  unfold optimum
  refine le_csInf ⟨1,0,p.protects_all mode 0⟩ ?_
  rintro r ⟨F,b⟩
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  exact b.finite g h l

end PolylogExtractors.ChangeCurve.Case

end

/-! ## Uniform convergence from below along each fixed ratio -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Case

variable {p : Case} {mode : Mode} {F : p.Map} {r R w ε Λ : ℝ} {H : ℕ}

theorem optimum_le (g : p.Valid) (u : p.protects mode F r) : p.optimum mode ≤ r := by
  refine csInf_le ?_ ⟨F,u⟩
  refine ⟨limitValue p.t p.ratio - (4+8/p.ratio) - p.t/2^p.n,?_⟩
  rintro R ⟨G,b⟩
  have w := b.finite g (H := 1) (by decide) (by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide))
  simp only [Nat.cast_one,div_one] at w
  linarith only [w]

theorem optimum_lower (t : ℕ) (hΛ : 0 < Λ) (hε : 0 < ε) :
    ∃ U : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
      U ≤ p.n → U ≤ p.l → limitValue t Λ - ε ≤ p.optimum mode := by
  obtain ⟨H,h⟩ := exists_nat_gt ((t+4+8/Λ)/ε)
  have hp : (0:ℝ) < H := (by positivity : (0:ℝ) < (t+4+8/Λ)/ε).trans h
  have hH : 0 < H := by exact_mod_cast hp
  refine ⟨H+H^4,?_⟩
  intro p mode g et el n l
  have z := optimum_finite g mode hH
    ((show H^4 ≤ p.l by omega).trans Nat.lt_two_pow_self.le)
  rw [et,el] at z
  have d : (H:ℝ) ≤ 2^p.n :=
    by exact_mod_cast (show H ≤ p.n by omega).trans Nat.lt_two_pow_self.le
  have e : (t:ℝ)/H + (4+8/Λ)/H ≤ ε := by
    rw [← add_div,div_le_iff₀ hp]
    linarith only [(div_lt_iff₀ hε).mp h]
  linarith only [z,div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) t) hp d,e]

theorem length_lower (t U : ℕ) (Λ : ℝ) :
    ∃ C : ℕ, ∀ p : Case, p.Valid → p.t = t → p.ratio = Λ → C*p.P ≤ p.k →
      U ≤ p.n ∧ U ≤ p.l := by
  obtain ⟨m,u⟩ := exists_nat_gt Λ
  refine ⟨1+m+U*(t+1),?_⟩
  intro p g e a d
  have i : (m:ℝ) < 2^m := by exact_mod_cast Nat.lt_two_pow_self
  have f : (2:ℝ)^p.k < 2^(m + p.obs + p.l*(p.t+1)) := by
    rw [pow_add,pow_add,pow_mul,mul_assoc]
    have k := (div_eq_iff (by positivity)).mp (show (2:ℝ)^p.k /
      (2^p.obs*(2^p.l)^(p.t+1)) = Λ from a)
    rw [k]
    exact mul_lt_mul_of_pos_right (u.trans i) (by positivity)
  have z := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp f
  have s : 1 ≤ p.P := by unfold P; omega
  have x : p.obs ≤ p.P := by unfold P; omega
  rw [add_mul,add_mul,one_mul] at d
  have y := Nat.le_mul_of_pos_right m s
  have w := Nat.le_mul_of_pos_right (U*(t+1)) s
  have f := Nat.le_mul_of_pos_right U (by omega : 0 < t+1)
  have c := g.2.1
  rw [e] at z
  exact ⟨by omega,Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < t+1)⟩

end PolylogExtractors.ChangeCurve.Case

end

/-! ## The entropy threshold for a prescribed tolerance -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

namespace Case
variable {p : Case} {m : Mode} {F : p.Map} {s r : ℝ} {B C : ℕ}

/-- Entropy threshold in `P`, `Q` and log₂ `P` for the prescribed tolerance. -/
@[expose] def enough (p : Case) (B : ℕ) :=
  B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k

theorem enough.weaken (e : p.enough B) (u : C ≤ B) : p.enough C :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u))).trans e

theorem enough.linear (e : p.enough B) : B*p.P ≤ p.k := by
  obtain ⟨i,j,_⟩ := basics p
  have z := Nat.pow_pos (n := 5) (Nat.clog_pos (b := 2) (by decide) (by omega : 1 < p.P))
  have t := Nat.pow_pos (n := 4) j
  exact (Nat.mul_le_mul_left B (Nat.le_self_pow (by decide : 5 ≠ 0) p.P)).trans
    ((Nat.le_mul_of_pos_right _ t).trans ((Nat.le_mul_of_pos_right _ z).trans e))

theorem protects.weaken (h : p.protects m F r) (u : r ≤ s) : p.protects m F s :=
  fun μ ν hμ hν A a f g => (h μ ν hμ hν A a f g).trans u

end Case

theorem Engine.bound (H : Engine) (t : ℕ) {Λ ε : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (p : Case) (m : Mode), p.Valid → p.t = t → p.ratio = Λ →
      p.enough B → H.admits m p ∧ p.protects m (H.run m p) (limitValue t Λ + ε) := by
  obtain ⟨x,hx⟩ := exists_nat_gt (max 1 (Ticket.Plan.slack t Λ/ε))
  have a := (max_lt_iff.mp hx).1.le
  have z : Ticket.Plan.slack t Λ / (x:ℝ) ≤ ε := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < x)]
    linarith only [(div_lt_iff₀ hε).mp (max_lt_iff.mp hx).2]
  obtain ⟨B,u⟩ := Case.select_ready H.seed.C H.C t (x^2) hΛ
  refine ⟨B,?_⟩
  intro p m g e l b
  obtain ⟨c,d⟩ := u p m g e l b
  have r : (x:ℝ)^2 ≤ 2^(H.ticket m p).e :=
    by exact_mod_cast (c.trans Nat.lt_two_pow_self.le)
  refine ⟨d,?_⟩
  rw [H.equation m p d]
  have k := (H.plan m p d).accurate a r
  change p.protects m _ (limitValue p.t p.ratio + Ticket.Plan.slack p.t p.ratio/x) at k
  rw [e,l] at k
  exact k.weaken (add_le_add le_rfl z)

end PolylogExtractors.ChangeCurve

end

/-! ## Uniform attainment of the asymptotic profile -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

/-- The program and its promise are fixed before the list size, ratio and tolerance. -/
theorem Engine.attains (H : Engine) (t : ℕ) (Λ ε : ℝ) (hΛ : 0 < Λ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
      p.enough B → H.admits mode p ∧ limitValue t Λ - ε ≤ p.optimum mode ∧
        p.protects mode (H.run mode p) (limitValue t Λ + ε) := by
  obtain ⟨A,a⟩ := H.bound t hΛ hε
  obtain ⟨U,u⟩ := Case.optimum_lower t hΛ hε
  obtain ⟨C,c⟩ := Case.length_lower t U Λ
  refine ⟨A+C,?_⟩
  intro p mode g e l f
  obtain ⟨v,s⟩ := a p mode g e l (f.weaken (Nat.le_add_right _ _))
  obtain ⟨n,r⟩ := c p g e l (f.weaken (Nat.le_add_left _ _)).linear
  exact ⟨v,u p mode g e l n r,s⟩

/-- At each fixed list length and ratio the optimum and the explicit error are
both within any prescribed tolerance of the same limiting value. -/
theorem attained :
    ∃ (D : Mode → Case → Prop) (G : (m : Mode) → (p : Case) → p.Map),
      Uniform D G ∧ ∀ (t : ℕ) (Λ ε : ℝ), 0 < Λ → 0 < ε →
      ∃ B : ℕ, ∀ (p : Case) (mode : Mode), p.Valid → p.t = t → p.ratio = Λ →
        B*p.P^5*p.Q^4*(Nat.clog 2 p.P)^5 ≤ p.k →
          D mode p ∧ limitValue t Λ - ε ≤ p.optimum mode ∧
          p.protects mode (G mode p) (limitValue t Λ + ε) := by
  obtain ⟨H⟩ := Engine.available
  exact ⟨H.admits,H.run,H.program,H.attains⟩

end PolylogExtractors.ChangeCurve

end

/-! ## The two elementary bounds at the half-error crossing -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve

open Majorant
variable {θ z a b μ ν Λ H : ℝ} {t : ℕ}

/-- A strict quadratic bound for the Poisson event of a nonzero count. -/
theorem missing_sq (h : 0 < z) (u : z ≤ 1) :
    2*(1-Real.exp (-z))^2 < z := by
  have p := Real.exp_bound' h.le u (by decide : 0 < 4)
  norm_num [sum_range_succ,Nat.factorial] at p
  have h' : (2-z)*Real.exp z ≤ 2+z := by
    refine (mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ 2-z)).trans ?_
    linarith only [pow_pos h 3,pow_pos h 4,pow_pos h 5]
  have a : 1-Real.exp (-z) ≤ 2*z/(2+z) := by
    rw [Real.exp_neg,← one_div]
    field_simp
    linarith only [h']
  have b : 0 ≤ 1-Real.exp (-z) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b a 2) zero_le_two)
  field_simp
  linarith only [sq_pos_of_pos (by linarith : 0 < 2-z)]

/-- Bernoulli's inequality at the exact stationary point. -/
theorem slope_gap (t : ℕ) (h : 0 < z) :
    (t+1)*(z-1) < z^(t+2)*Real.exp (-1) := by
  let x : ℝ := -1/((t:ℝ)+2)
  have e : x+1 < Real.exp x := Real.add_one_lt_exp
    (by unfold x; exact div_ne_zero (by norm_num) (by positivity))
  have u : ((t:ℝ)+2)*x = -1 := mul_div_cancel₀ _ (by positivity)
  have b : 0 ≤ x+1 := by unfold x; field_simp; linarith
  have d := one_add_mul_le_pow (show -2 ≤ z*(x+1)-1 by linarith [mul_nonneg h.le b]) (t+2)
  rw [add_sub_cancel,mul_pow] at d
  push_cast at d
  have s := pow_lt_pow_left₀ e b (by omega : t+2 ≠ 0)
  rw [← Real.exp_natCast_mul] at s
  push_cast at s
  rw [u] at s
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left s (pow_pos h _))
  linarith only [d,congrArg (fun d => z*d) u]

end PolylogExtractors.ChangeCurve

end
