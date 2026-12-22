module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.RingTheory.TensorProduct.Finite
public import PEStaggerLong
import PEOneSlopeEnd

public section
noncomputable section

/-! # Products and separate weights for low-rank approximations -/

section

open Classical

namespace PolylogExtractors.Lift

variable {X Y : Type}

/-- Each product column comes from a pure tensor of the two column spaces. -/
private theorem product_rank [Fintype X] (A B : Matrix X Y ℂ) :
    (A.hadamard B).rank ≤ A.rank * B.rank := by
  let U := Submodule.span ℂ (Set.range A.col)
  let V := Submodule.span ℂ (Set.range B.col)
  let m := (LinearMap.mul' ℂ (X → ℂ)).comp (TensorProduct.map U.subtype V.subtype)
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono (t := m.range) ?_).trans (m.finrank_range_le.trans_eq ?_)
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    let a : U := ⟨A.col y, Submodule.subset_span ⟨y, rfl⟩⟩
    let b : V := ⟨B.col y, Submodule.subset_span ⟨y, rfl⟩⟩
    exact ⟨TensorProduct.tmul ℂ a b, rfl⟩
  · rw [Module.finrank_tensorProduct]
    rfl

private theorem error_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if q then 0 else (1 : ℝ)) ≤ (if p then 0 else 1) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h hp)]
  rw [ite_eq_right hp]
  split <;> simp

variable [Fintype X] [Fintype Y] {h H L K : ℕ} {F G : X → Y → ℝ}

theorem Fits.mono (e : Fits F H L) {H' L' : ℕ} (hh : H' ≤ H) (hl : L ≤ L') :
    Fits F H' L' := by
  intro μ ν hμ hν
  obtain ⟨A, ha, he⟩ := e μ ν hμ hν
  exact ⟨A, ha.trans (Nat.pow_le_pow_right (by decide) hl),
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh))⟩

/-- Split the allowed error equally between the two factors. -/
theorem Fits.mul (e : Fits F (H + 1) L) (g : Fits G (H + 1) K) :
    Fits (fun x y => F x y * G x y) H (L + K) := by
  intro μ ν hμ hν
  obtain ⟨A, ha, ea⟩ := e μ ν hμ hν
  obtain ⟨B, hb, eb⟩ := g μ ν hμ hν
  refine ⟨A.hadamard B, (product_rank A B).trans ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul ha hb
  refine le_trans ?_ ((add_le_add ea eb).trans_eq ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (hμ.1 x)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν.1 y)
    rw [Matrix.hadamard_apply, Complex.ofReal_mul]
    by_cases ha' : A x y = (F x y : ℂ)
    · rw [ite_eq_left ha', zero_add]
      exact error_mono fun hb' => congrArg₂ (· * ·) ha' hb'
    rw [ite_eq_right ha']
    exact le_trans (b := (1 : ℝ)) (by split <;> simp)
      (le_add_of_nonneg_right (by split <;> simp))
  · rw [pow_succ, div_mul_eq_div_div, add_halves]

theorem Profile.mono (e : Profile F h L) {g K : ℕ} (hh : h ≤ g) (hl : L ≤ K) :
    Profile F g K :=
  ⟨e.1, fun H hH => (e.2 H (hh.trans hH)).mono le_rfl (Nat.mul_le_mul_right H hl)⟩

theorem Profile.mul (e : Profile F h L) (g : Profile G h K) (hh : 1 ≤ h) :
    Profile (fun x y => F x y * G x y) h (2 * (L + K)) := by
  constructor
  · intro x y
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (e.1 x y)).trans (g.1 x y)
  intro H hH
  have hs : h ≤ H + 1 := Nat.le_succ_of_le hH
  refine ((e.2 (H + 1) hs).mul (g.2 (H + 1) hs)).mono le_rfl ?_
  rw [← add_mul, mul_comm 2 (L + K), mul_assoc, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (hh.trans hH))

/-- Diagonal scaling preserves every correct entry and cannot increase the rank. -/
theorem Profile.weights (e : Profile F h L) {u : X → ℝ} {v : Y → ℝ}
    (hu : Weight u) (hv : Weight v) : Profile (fun x y => u x * v y * F x y) h L := by
  constructor
  · intro x y
    rw [abs_mul, abs_mul]
    have huv := (mul_le_of_le_one_left (abs_nonneg _) (hu x)).trans (hv y)
    exact (mul_le_of_le_one_left (abs_nonneg _) huv).trans (e.1 x y)
  intro H hH μ ν hμ hν
  obtain ⟨A, ha, ea⟩ := e.2 H hH μ ν hμ hν
  let D := Matrix.diagonal fun x => (u x : ℂ)
  let E := Matrix.diagonal fun y => (v y : ℂ)
  refine ⟨D * A * E, (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right D A).trans ha), le_trans ?_ ea⟩
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 x)
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hν.1 y)
  refine error_mono fun hxy => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hxy, Complex.ofReal_mul,
    Complex.ofReal_mul, mul_right_comm]

end PolylogExtractors.Lift

end

/-! ## From a rank profile to a Walsh approximation -/

section

namespace PolylogExtractors.Lift

theorem Profile.approx {X Y : Type} [Fintype X] [Fintype Y] {h L : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {M : X → Y → ℝ}
    (hm : Profile M h L) (hμ : Source μ 0) (hν : Source ν 0) :
    WalshApproximation μ ν M L h := by
  intro H hh
  obtain ⟨B,hb,he⟩ := hm.2 H (Nat.cast_le.mp hh) μ ν hμ hν
  refine ⟨B, ?_, ?_⟩
  · rw [← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast hb
  · simp_rw [Finset.mul_sum] at he
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_)) he
    split <;> simp

end PolylogExtractors.Lift

end

/-! ## Using the one-sided Walsh estimate with integer budgets -/

section

namespace PolylogExtractors.Vary

open Lift

private theorem ratio {e m K : ℕ} (hk : 1 ≤ K) (hm : 2*m ≤ 2^e*K) :
    Real.logb 2 (2*(m:ℝ)/K) ≤ e := by
  rcases m with _ | m
  · simp
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast, div_le_iff₀ hp]
  exact_mod_cast hm

/-- The profile already admits arbitrary independent restrictions. -/
theorem slope : ∃ C : ℕ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    {m h K T L e : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {M : X → Y → ℝ}, 1 ≤ T → 1 ≤ h → 1 ≤ K → 1 ≤ L → 2*m ≤ 2^e*K →
    C*h*T*L^2*e ≤ K → Source μ 0 → Source ν 0 →
    (∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^K) → Spread ν b (1/(20*(T:ℝ))) →
    Profile M h L → |∑ x, ∑ y, μ x * ν y * M x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^h := by
  obtain ⟨C,hC,corr⟩ := Proofs.oneSlope
  refine ⟨⌈20*C⌉₊, Nat.ceil_pos.mpr (by positivity), ?_⟩
  intro X Y _ _ m h K T L e μ ν a b M ht hh hk hl hm hr hμ hν ha hb hM
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  refine corr X Y m h K (1/(20*(T:ℝ))) L h μ ν a b M hp (by positivity) ?_
    (by exact_mod_cast hl) (by exact_mod_cast hh) le_rfl hμ hν ?_ hb hM.1 (hM.approx hμ hν) ?_
  · exact (div_le_one (by positivity)).mpr (by linarith)
  · simpa only [Real.rpow_natCast] using ha
  · calc
      _ ≤ C*h*(L:ℝ)^2/(1/(20*(T:ℝ)))*e :=
        mul_le_mul_of_nonneg_left (ratio hk hm) (by positivity)
      _ = (20*C)*h*(T:ℝ)*(L:ℝ)^2*e := by rw [one_div, div_inv_eq_mul]; ring
      _ ≤ (↑⌈20*C⌉₊:ℝ)*h*(T:ℝ)*(L:ℝ)^2*e := by gcongr; exact Nat.le_ceil _
      _ ≤ _ := by exact_mod_cast hr

end PolylogExtractors.Vary

end

/-! ## Applying selector domination before fixing the tuple of numerical choices -/

section

open Classical

namespace PolylogExtractors.Folded

open Finset Compression

variable {n s m k b r : ℕ} {μ ν : Word n → ℝ} {E : Word s → Word n → Word m}
  {σ : Word n → Word s} {A δ ε : ℝ} {f g : Changes n r}

/-- The retained summand and the index obey the event bound with factor A and error δ. -/
@[expose] def Domination (k : ℕ) (A δ : ℝ) (σ : Word n → Word s) : Prop :=
  ∀ (p q : Word n → ℝ), Source p k → Source q k →
  ∀ (side : Word n → Word n → Word n),
    (side = (fun x _ => x) ∨ side = (fun _ y => y)) →
    ∀ D : Word n → Word s → Prop,
      (∑ x, ∑ y, if D (side x y) (σ (x+y)) then p x * q y else 0) ≤
        A * (∑ x, ∑ y, p x * q y *
             ∑ z, if D (side x y) z then 1 / (2:ℝ)^s else 0) + δ

theorem uniform (p : Source μ k) (hm : Readout.Marked E k b ε) :
    (∑ x, μ x * ∑ t, if mark μ E b x t then 1/(2:ℝ)^s else 0) ≤ ε := by
  have h := hm μ p
  simp only [mul_sum] at h ⊢
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  unfold mark marginalLaw fair
  rw [mul_left_comm]
  congr 1
  rw [mul_ite,mul_one,mul_zero]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

theorem selected (p : Source μ k) (q : Source ν k) (hm : Readout.Marked E k b ε)
    (dom : Domination k A δ σ) (hA : 0 ≤ A) :
    (∑ x, ∑ y, if mark μ E b x (σ (x+y)) then μ x * ν y else 0) ≤ A * ε + δ := by
  apply (dom μ ν p q (fun x _ => x) (Or.inl rfl) (mark μ E b)).trans
  simp only [← sum_mul,← mul_sum,q.2.1,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (uniform p hm) hA) le_rfl

theorem selected_right (p : Source μ k) (q : Source ν k) (hm : Readout.Marked E k b ε)
    (dom : Domination k A δ σ) (hA : 0 ≤ A) :
    (∑ x, ∑ y, if mark ν E b y (σ (x+y)) then μ x * ν y else 0) ≤ A * ε + δ := by
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (selected q p hm dom hA)
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [add_comm x y,mul_comm]

/-- Positive original atoms with a light label at the chosen index. -/
@[expose] def part (μ : Word n → ℝ) (E : Word s → Word n → Word m) (b : ℕ) (t : Word s) :=
  univ.filter fun x => 0 < μ x ∧ ¬mark μ E b x t

theorem light (μ : Word n → ℝ) (E : Word s → Word n → Word m) (b : ℕ) (t : Word s) :
    Replace.Light μ (part μ E b t) (E t) b :=
  fun _ h => le_of_not_gt (mem_filter.mp h).2.2

/-- Only the distinguished projection needs the light marginal condition. -/
@[expose] def parts (μ ν : Word n → ℝ) (E : Word s → Word n → Word m)
    (b : ℕ) (o : Bundle r s) := (part μ E b (o none),part ν E b (o none))

/-- Retain the event of the full tuple while taking a sum on each product. -/
@[expose] def kept (μ ν : Word n → ℝ) (E : Word s → Word n → Word m) (b : ℕ)
    (σ : Word n → Word s) (f g : Changes n r) (G : Word n → Word n → ℝ) :=
  ∑ o, onBox μ ν (parts μ ν E b o)
    (fun x y => if choice σ f g x y = o then G x y else 0)

theorem kept_eq (G : Word n → Word n → ℝ) :
    kept μ ν E b σ f g G = ∑ x, ∑ y,
      if x ∈ part μ E b (σ (x+y)) ∧ y ∈ part ν E b (σ (x+y)) then
        μ x * ν y * G x y else 0 := by
  have e (o : Bundle r s) :
      onBox μ ν (parts μ ν E b o) (fun x y => if choice σ f g x y = o then G x y else 0) =
        ∑ x, ∑ y, if choice σ f g x y = o then
          (if x ∈ part μ E b (o none) ∧ y ∈ part ν E b (o none) then μ x*ν y*G x y else 0)
          else 0 := by
    unfold onBox parts
    simp only [part,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : 0 < μ x ∧ ¬mark μ E b x (o none)
    · simp only [h]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : 0 < ν y ∧ ¬mark ν E b y (o none) <;>
        by_cases hc : choice σ f g x y = o <;> simp [h,hy,hc]
    simp [h]
  unfold kept
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  rfl

theorem kept_bound (p : Source μ k) (q : Source ν k) (hδ : 0 ≤ δ)
    (E : Word s → Word n → Word m) (b : ℕ) (σ : Word n → Word s) (f g : Changes n r) :
    kept μ ν E b σ f g (fun _ _ => δ) ≤ δ := by
  rw [kept_eq]
  apply le_trans (b := ∑ x, ∑ y, μ x*ν y*δ)
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (p.1 _) (q.1 _)) hδ
  simp only [← sum_mul,← mul_sum,p.2.1,q.2.1,mul_one,one_mul,le_refl]

theorem discard (p : Source μ k) (q : Source ν k) (hm : Readout.Marked E k b ε)
    (dom : Domination k A δ σ) (hA : 0 ≤ A)
    (f g : Changes n r) {G : Word n → Word n → ℝ} (hG : ∀ x y, |G x y| ≤ 1) :
    (∑ x, ∑ y, μ x*ν y*G x y) ≤ kept μ ν E b σ f g G + 2 * (A * ε + δ) := by
  rw [kept_eq,two_mul]
  have h := add_le_add (selected p q hm dom hA) (selected_right p q hm dom hA)
  refine le_trans ?_ (add_le_add le_rfl h)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rcases (p.1 x).eq_or_lt with hx|hx
  · simp [← hx]
  rcases (q.1 y).eq_or_lt with hy|hy
  · simp [← hy]
  have hn := mul_nonneg hx.le hy.le
  have ht := mul_le_of_le_one_right hn (abs_le.mp (hG x y)).2
  by_cases a : mark μ E b x (σ (x+y)) <;> by_cases c : mark ν E b y (σ (x+y)) <;>
    simp [part,a,c,hx,hy] <;> linarith only [hn,ht,(abs_le.mp (hG x y)).2]

end PolylogExtractors.Folded

end

/-! ## Input and label entropy after restriction to a product -/

section

open Classical

namespace PolylogExtractors.Folded

open Finset Boxes

variable {X : Type} [Fintype X] {m k a b r : ℕ} {p : X → ℝ} {s : Finset X}

private theorem after_loss {x y : ℝ} (hx : x ≤ 1/(2:ℝ)^b)
    (hy : 1/(2:ℝ)^r ≤ y) (room : r+a ≤ b) : x/y ≤ 1/(2:ℝ)^a := by
  have h : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [div_le_iff₀ h]
  apply hx.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [div_mul_div_comm,one_mul,← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- A conditioning event of mass at least 2^(-r) costs at most r input bits. -/
theorem input_source (hp : Source p k) (hs : 1/(2:ℝ)^r ≤ wt p s) (room : r+a ≤ k) :
    Source (Boxes.cond p s) a := by
  have h := is_source hp.1 (lt_of_lt_of_le (by positivity) hs)
  refine ⟨h.1,h.2.1,fun x => ?_⟩
  unfold Boxes.cond
  split
  · exact after_loss (hp.2.2 _) hs room
  positivity

/-- Only the labels of inputs inside the retained piece need the original atom cap. -/
theorem label_source {f : X → Word m} (hp : Source p k) (hs : 1/(2:ℝ)^r ≤ wt p s)
    (light : Replace.Light p s f b) (room : r+a ≤ b) :
    Source (marginalLaw (Boxes.cond p s) f) a := by
  have h := is_source hp.1 (lt_of_lt_of_le (by positivity) hs)
  refine ⟨Net.marg_pos h.1 f,(Net.marg_sum _ _).trans h.2.1,fun z => ?_⟩
  refine le_trans (b := wt p (s.filter fun x => f x = z) / wt p s) (le_of_eq ?_) ?_
  · refine Eq.trans ?_ (restrict_test p s (fun x => f x = z))
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  apply after_loss _ hs room
  by_cases hz : ∃ x ∈ s, f x = z
  · obtain ⟨x,hx,rfl⟩ := hz
    refine le_trans ?_ (light x hx)
    rw [wt,sum_filter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
    · apply le_of_eq
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> rfl
    intro y _ _
    split
    · exact hp.1 _
    exact le_rfl
  have e : s.filter (fun x => f x = z) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun i => hz ⟨x,i.1,i.2⟩
  simp [e,wt]

end PolylogExtractors.Folded

end
