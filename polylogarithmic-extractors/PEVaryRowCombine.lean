module

public import PEJointRankPairs

public section
noncomputable section

/-! # All rival inputs differ from the first -/

section

open Classical Finset
namespace PolylogExtractors.Lift
open Compression

private theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · simp [ind, h]
  have hn : ind (∀ i, P i) = 0 := ite_eq_right h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact hn.trans (prod_eq_zero (mem_univ i) (show ind (P i) = 0 from ite_eq_right hi)).symm

private theorem separate {n : ℕ} (a b x y : Word n) :
    a + b ≠ x + y ↔ a + x ≠ b + y := by
  have neg (z : Word n) : -z = z := funext fun _ => ZMod.neg_eq_self_mod_two _
  apply not_congr
  rw [add_comm x y, ← sub_eq_sub_iff_add_eq_add, sub_eq_add_neg,
    sub_eq_add_neg, neg, neg, add_comm y b]

theorem distinct_profile {n r h : ℕ} (hr : r+1 ≤ h) (f g : Changes n r) :
    Profile (fun x y => ind (distinct f g x y)) h 16 := by
  refine ⟨fun x y => (abs_of_nonneg (Compression.unit
    (distinct f g x y)).1).le.trans (Compression.unit _).2, ?_⟩
  intro k hk
  let u := fun (i : Fin r) (x : Word n) => f i x + x
  let v := fun (i : Fin r) (y : Word n) => g i y + y
  let G := fun i x y => ind (u i x ≠ v i y)
  have he : (fun x y => ind (distinct f g x y)) = fun x y => ∏ i, G i x y := by
    funext x y
    simp only [distinct, changed, separate, ind_forall, G, u, v]
  rw [he]
  apply fix_sample
  exact Weighted.adapt (p := r) (P := 4) (B := 2) G (by omega)
    (fun i => Weighted.pairs (r+k) (u i) (v i))

end PolylogExtractors.Lift

end

/-! ## Changing the scalar field of a selector approximant -/

section

open Classical Finset

namespace PolylogExtractors.Lift

variable {X Y : Type} [Fintype Y]

private theorem factors {K : Type} [Field K] (A : Matrix X Y K) :
    ∃ (u : X → Fin A.rank → K) (v : Fin A.rank → Y → K),
      ∀ x z, A x z = ∑ k, u x k * v k z := by
  let S := Submodule.span K (Set.range A.col)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := Module.finBasisOfFinrankEq K S A.finrank_span_range_col
  let c (z : Y) : S := ⟨A.col z, Submodule.subset_span ⟨z, rfl⟩⟩
  refine ⟨fun x k => (b k).val x, fun k z => b.repr (c z) k, ?_⟩
  intro x z
  have h := congrArg (fun w : S => w.val x) (b.sum_repr (c z))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, c, Matrix.col_apply] using h.symm

/-- The real column factorization works over the complex numbers as well. -/
theorem rank_complexify (A : Matrix X Y ℝ) :
    (Matrix.of fun x y => (A x y : ℂ)).rank ≤ A.rank := by
  obtain ⟨u, v, h⟩ := factors A
  let U : Matrix X (Fin A.rank) ℂ := Matrix.of fun x i => (u x i : ℂ)
  let V : Matrix (Fin A.rank) Y ℂ := Matrix.of fun i y => (v i y : ℂ)
  have eq : (Matrix.of fun x y => (A x y : ℂ)) = U * V := by
    ext x y
    rw [Matrix.of_apply, h, Complex.ofReal_sum, Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _
  rw [eq]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

/-- Taking real parts doubles the number of basis columns at most. -/
theorem rank_real_part (A : Matrix X Y ℂ) :
    (Matrix.of fun x y => (A x y).re).rank ≤ 2 * A.rank := by
  obtain ⟨u, v, h⟩ := factors A
  let I := Fin A.rank ⊕ Fin A.rank
  let U : Matrix X I ℝ := Matrix.of fun x =>
    Sum.elim (fun i => (u x i).re) (fun i => (u x i).im)
  let V : Matrix I Y ℝ := Matrix.of <|
    Sum.elim (fun i y => (v i y).re) (fun i y => -(v i y).im)
  have eq : (Matrix.of fun x y => (A x y).re) = U * V := by
    ext x y
    rw [Matrix.of_apply, h, Complex.re_sum, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Complex.mul_re, U, V, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      mul_neg, sum_neg_distrib, sum_add_distrib, sub_eq_add_neg]
  rw [eq]
  exact (Matrix.rank_mul_le_left U V).trans (by
    simpa only [I, Fintype.card_sum, Fintype.card_fin, two_mul] using U.rank_le_card_width)

end PolylogExtractors.Lift

end

/-! ## Passing between real simultaneous tests and the complex profiles -/

section

open Classical Finset

namespace PolylogExtractors

open Compression

variable {n s H T : ℕ} {σ : Word n → Word s} {L : ℝ}

namespace Lift

/-- The log-rank coefficient is independent of the number of prescribed answers. -/
theorem simultaneous_profiles (hσ : MultiSelectorRank L σ)
    (ht : 1 ≤ T) (hn : T ≤ n) (hh : T*s ≤ H)
    {X Y : Type} [Fintype X] [Fintype Y]
    (x : Fin T → X → Word n) (y : Fin T → Y → Word n) (w : Fin T → Word s) :
    Profile (fun u v => ind (∀ i, σ (x i u + y i v) = w i)) H
      (⌈L⌉₊ * (scale n)^2) := by
  refine ⟨fun u v => ?_, ?_⟩
  · rw [abs_of_nonneg (Compression.unit _).1]
    exact (Compression.unit _).2
  intro k hk p q hp hq
  obtain ⟨A, hr, he⟩ := hσ T k ht hn (hh.trans hk) X Y p q hp hq x y w
  refine ⟨Matrix.of fun u v => (A u v : ℂ), (rank_complexify A).trans ?_, ?_⟩
  · have hle : (A.rank : ℝ) ≤ (2 : ℝ) ^ (⌈L⌉₊ * (scale n)^2 * k) := by
      rw [← Real.rpow_natCast]
      refine hr.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      push_cast
      rw [mul_right_comm (⌈L⌉₊ : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.le_ceil L) (by positivity)) (by positivity)
    exact_mod_cast hle
  refine le_trans ?_ he
  simp only [mul_sum, mul_ite, mul_zero, mul_one, Matrix.of_apply, Complex.ofReal_inj]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => by
    by_cases hc : ∀ i, σ (x i u + y i v) = w i <;> simp [ind, hc]

/-- A complex approximation can be replaced by its real part at the cost of
one additional bit in the log rank, with exactly the same error tolerance. -/
theorem simultaneous_of_profiles {K : ℕ}
    (hs : ∀ T : ℕ, 1 ≤ T → T ≤ n → ∀ (X Y : Type) [Fintype X] [Fintype Y]
      (x : Fin T → X → Word n) (y : Fin T → Y → Word n) (w : Fin T → Word s),
      Profile (fun u v => ind (∀ i, σ (x i u + y i v) = w i)) (T*s) K)
    (hk : (K : ℝ) + 1 ≤ L * (scale n : ℝ)^2) :
    MultiSelectorRank L σ := by
  intro t h ht hn hh X Y _ _ p q hp hq x y w
  by_cases hz : h = 0
  · subst h
    refine ⟨0, ?_, ?_⟩
    · simp
    calc
      _ ≤ ∑ u, ∑ v, p u * q v := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        split_ifs <;> first | exact mul_nonneg (hp.1 u) (hq.1 v) | exact le_rfl
      _ = _ := by simp only [← mul_sum, hq.2.1, mul_one, hp.2.1, pow_zero, div_one]
  obtain ⟨A, hr, he⟩ := (hs t ht hn X Y x y w).2 h hh p q hp hq
  refine ⟨Matrix.of fun u v => (A u v).re, ?_, ?_⟩
  · have cost : 2 * A.rank ≤ 2 ^ ((K+1)*h) := by
      refine (Nat.mul_le_mul_left 2 hr).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by rw [add_mul, one_mul]; omega)
    have hpow : (2 : ℝ) ^ ((K+1)*h) ≤ (2 : ℝ) ^ (L * h * (scale n : ℝ)^2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      push_cast
      rw [mul_right_comm L]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    refine le_trans ?_ hpow
    exact_mod_cast (rank_real_part A).trans cost
  refine le_trans ?_ he
  simp only [mul_sum, mul_ite, mul_zero, mul_one, Matrix.of_apply]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases heq : A u v = (ind (∀ i, σ (x i u + y i v) = w i) : ℂ)
  · have e : (A u v).re = if ∀ i, σ (x i u + y i v) = w i then 1 else 0 := by
      rw [heq, Complex.ofReal_re]
      by_cases hc : ∀ i, σ (x i u + y i v) = w i <;> simp [ind,hc]
    rw [ite_eq_left heq]
    simp only [e, ↓reduceIte, le_refl]
  rw [ite_eq_right heq]
  split_ifs <;> first | exact mul_nonneg (hp.1 u) (hq.1 v) | exact le_rfl

end Lift
end PolylogExtractors

end

/-! ## Approximation on each numerical tuple, without a factor for the number of changes -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Compression Lift

variable {n s r h P T ρ H : ℕ} {σ : Word n → Word s} {L : ℝ} {F : Word n → Word n → ℝ}

theorem prescribed (hn : r+1 ≤ n) (hh : (r+1)*s ≤ h)
    (hs : MultiSelectorRank L σ)
    (f g : Changes n r) (o : Bundle r s) :
    Profile (fun x y => ind (Compression.choice σ f g x y = o)) h
      (⌈L⌉₊ * (scale n)^2) := by
  let e := (Fintype.equivFinOfCardEq (Compression.count r)).symm
  have test := simultaneous_profiles hs (Nat.succ_pos _) hn hh
    (fun i x => side f x (e i)) (fun i y => side g y (e i)) (fun i => o (e i))
  have same (x y : Word n) : (Compression.choice σ f g x y = o) ↔
      ∀ i, σ (side f x (e i) + side g y (e i)) = o (e i) := by
    refine ⟨fun he i => congrFun he (e i), ?_⟩
    intro he
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact he i
  simp only [same]
  exact test

/-- The only rank expense beyond the test in the rate case is the
simultaneous check of distinct arguments. -/
theorem plain_profiles (hr : r+1 ≤ h) (hp : 1 ≤ P) (ht : T*P ≤ h)
    (hf : ProductTest F ρ P T) (f g : Changes n r) :
    Profile (fun x y => F x y * ind (distinct f g x y)) h (4096*(ρ+1)) ∧
    Profile (fun x y => ind (distinct f g x y)) h (4096*(ρ+1)) := by
  have d := distinct_profile hr f g
  exact ⟨((hf.profile hp ht).mul d (by omega)).mono le_rfl (by omega),
    d.mono le_rfl (by omega)⟩

theorem masks (hn : r+1 ≤ n) (hh : (r+1)*s ≤ h) (hr : r+1 ≤ h)
    (hp : 1 ≤ P) (ht : T*P ≤ h) (hf : ProductTest F ρ P T)
    (hs : MultiSelectorRank L σ) (hL : ⌈L⌉₊ ≤ H) (hH : 1 ≤ H)
    (f g : Changes n r) (o : Bundle r s) :
    Profile (fun x y => F x y * ind (keep σ f g o x y)) h (4096*(H*(ρ+scale n^2))) ∧
    Profile (fun x y => ind (keep σ f g o x y)) h (4096*(H*(ρ+scale n^2))) := by
  have pos : 1 ≤ h := by omega
  have d := distinct_profile hr f g
  have choice := prescribed hn hh hs f g o
  have e (x y : Word n) : ind (keep σ f g o x y) =
      ind (Compression.choice σ f g x y = o) * ind (distinct f g x y) := by
    by_cases he : Compression.choice σ f g x y = o <;> simp [he,keep,ind]
  simp only [e]
  have bound := choice.mul d pos
  have h₁ := Nat.mul_le_mul_right (scale n ^ 2) hL
  have h₂ := Nat.le_mul_of_pos_left ρ hH
  have h₃ : 1 ≤ H*scale n^2 := Nat.mul_pos hH (Nat.pow_pos (by unfold scale; omega))
  rw [Nat.mul_add H]
  exact ⟨((hf.profile hp ht).mul bound pos).mono le_rfl (by omega),
    bound.mono le_rfl (by omega)⟩

end PolylogExtractors.Vary

end

/-! ## Passing from the logarithmic-branch score to both signed distances -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Compression Tower

variable {i j l h s J b H : ℕ} {L A δ ε : ℝ}

theorem works_of {p : Seed}
    {σ : Word p.n → Word s}
    {C : Word l → Word (deg j+deg j) → Word p.d}
    {E : Word s → Word p.n → Word (deg i+deg i)}
    (Eadd : ∀ u x y, E u (x+y) = E u x + E u y)
    (hm : Readout.Marked E p.k b ε) (dom : Folded.Domination p.k A δ σ) (hA : 0 ≤ A)
    (hs : MultiSelectorRank L σ) (hL : ⌈L⌉₊ ≤ H) (hH : 1 ≤ H)
    (hn : p.R+1 ≤ p.n) (ht : (p.R+1)*s ≤ h)
    (hp : (p.R+1)*(scale p.n + p.a + p.d) ≤ h)
    (hc : ∀ r ≤ p.R, Comparison.Controls r l (deg j) p.d h J C)
    (fit : ∀ r ≤ p.R, ∃ K e g a k, Shape i j l r (p.R+1) J h
      (4096*(H*(p.ρ+scale p.n^2))) K e g a b k)
    (cost : ∀ r ≤ p.R, total r s p.n j h A ε δ ≤ 1/2^p.a) :
    p.joint (output i j σ E C) := by
  intro μ ν p' z r hr f g F ω hf hw
  obtain ⟨K,e,gap,a,k,shape⟩ := fit r hr
  have hP : 1 ≤ scale p.n + p.a + p.d := by unfold scale; omega
  have h₁ := Nat.succ_le_succ hr
  have h₂ := (Nat.mul_le_mul_right s h₁).trans ht
  have h₃ := h₁.trans ((Nat.le_mul_of_pos_right _ hP).trans hp)
  have prof := masks (h₁.trans hn) h₂ h₃ hP hp hf hs hL hH f g
  have flip := masks (h₁.trans hn) h₂ h₃ hP hp hf.flip hs hL hH g f
  refine ⟨(fixed_weight shape p' z (fun x y => (hf.unit x y).le) hw Eadd
    (hc r hr) hm dom hA f g prof).trans (cost r hr), ?_⟩
  exact (reversed _ _ _ _ _ _ _).le.trans
    ((fixed_weight shape z p' (fun x y => (hf.flip.unit x y).le) hw Eadd
      (hc r hr) hm dom hA g f flip).trans (cost r hr))

end PolylogExtractors.Vary

end

/-! ## Both-sided guarantee of the selector branch -/

section

namespace PolylogExtractors.Vary.LogCase

theorem works {u : Adviser} {v : Picker} (w : LogCase u v) : w.p.joint w.eval := by
  refine works_of w.additive w.marked (v.dom w.input w.selection) (by positivity)
    (v.law _).2 (le_max_right _ _) v.scale_pos w.job.limit w.job.strong.1 w.job.strong.2
    (fun r h => w.job.controls (Nat.succ_le_succ h)) ?_ w.cost
  exact fun r h => ⟨_,_,_,_,_,w.shape h⟩

end PolylogExtractors.Vary.LogCase

end

/-! ## A single algorithm chooses between the two families of projections -/

section

namespace PolylogExtractors.Vary

variable {A C D : ℕ} {u : Adviser} {v : Picker}

abbrev plan (hc : logFee u v ≤ C) (p : JointCases A C)
    (h : first C p.val ≤ p.val.k) : LogCase u v :=
  ⟨p.val,p.property.1,p.property.2.2.1,p.property.2.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans h⟩

abbrev rest (hd : D ≤ C) (p : JointCases A C) (h : ¬first C p.val ≤ p.val.k) :
    RateCases A D :=
  ⟨p.val,p.property.1,p.property.2.1,p.property.2.2.1,p.property.2.2.2.1,
    p.property.2.2.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))).trans
      (p.property.2.2.2.2.2.resolve_left h)⟩

theorem combine (a : Adviser) (s : Picker) (fast : WithRows A D) : JointSeed A := by
  let C := max (logFee a s) D
  have hc : logFee a s ≤ C := le_max_left _ _
  have hd : D ≤ C := le_max_right _ _
  have pos := (logFee_pos a s).trans hc
  obtain ⟨G,works,run⟩ := fast
  let I := JointCases A C
  let F (p : I) : Word p.val.n → Word p.val.d :=
    if h : first C p.val ≤ p.val.k then (plan hc p h).eval else G (rest hd p h)
  refine ⟨C,pos,F,?_,?_⟩
  · intro p
    by_cases h : first C p.val ≤ p.val.k
    · rw [show F p = (plan hc p h).eval from dite_eq_left h]
      exact (plan hc p h).works
    · rw [show F p = G (rest hd p h) from dite_eq_right h]
      exact works (rest hd p h)
  have hk : Program (size (A := A) (C := C)) file (fun x => x.1.val.k) :=
    Program.reg 1 (fun _ => rfl)
      ((Bounded.self _).of_le (fun x => x.1.property.2.2.2.1)).fits
  apply Program.promisedLE (choice pos) hk
  · let Y := {x : Input A C // first C x.1.val ≤ x.1.val.k}
    let w (y : Y) := plan hc y.val.1 y.property
    exact (LogCase.program w (fun y => y.val.2)).agree fun y => by
      have h : F y.val.1 = (w y).eval := dite_eq_left y.property
      exact congrArg (fun f => number (f y.val.2)) h.symm
  · let Y := {x : Input A C // ¬first C x.1.val ≤ x.1.val.k}
    have call := run.lift (w := fun y : Y => file y.val) (m := fun y => size y.val)
      (fun y : Y => ⟨rest hd y.val.1 y.property,y.val.2⟩) 0 (.self _) (fun _ _ => rfl)
    exact call.agree fun y => by
      have h : F y.val.1 = G (rest hd y.val.1 y.property) := dite_eq_right y.property
      exact congrArg (fun f => number (f y.val.2)) h.symm

end PolylogExtractors.Vary

end
