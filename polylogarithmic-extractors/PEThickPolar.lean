module

public import PEFoldedConditional
public import PEStoryPrices

public section
noncomputable section

/-! # Normalizing the rows with infrequent labels -/

section

open Classical Finset

namespace PolylogExtractors.Vary

open Boxes
variable {X : Type} [Fintype X] {μ : X → ℝ} {m h K : ℕ}

/-- If the light part is large enough to need a test, conditioning on it
costs at most h bits of label entropy. -/
theorem restrict_light (hμ : Source μ 0) (E : Finset X) (a : X → Word m)
    (light : ∀ x ∈ E, marginalLaw μ a (a x) ≤ 1/(2:ℝ)^(h+K))
    (G : X → ℝ) (top : ∀ x, |G x| ≤ 1)
    (test : ∀ p : X → ℝ, Source p 0 →
      (∀ z, marginalLaw p a z ≤ 1/(2:ℝ)^K) → |∑ x, p x * G x| ≤ 1/(2:ℝ)^h) :
    |∑ x ∈ E, μ x * G x| ≤ 1/(2:ℝ)^h := by
  by_cases low : wt μ E ≤ 1/(2:ℝ)^h
  · exact (real_cap μ E G hμ.1 (fun x _ => top x)).trans low
  have pos : 0 < wt μ E := lt_trans (by positivity) (lt_of_not_ge low)
  have big := Folded.label_source (f := a) hμ (le_of_not_ge low) light le_rfl
  have good := test _ (is_source hμ.1 pos) big.2.2
  rw [restrict_sum, abs_div, abs_of_pos pos, div_le_iff₀ pos] at good
  exact good.trans (mul_le_of_le_one_right (by positivity)
    ((up hμ.1 (subset_univ E)).trans hμ.2.1.le))

end PolylogExtractors.Vary

end

/-! ## Correlation on the light rows for any one frequency -/

section

open Classical Finset

namespace PolylogExtractors.Vary

open Lift

/-- Positive constant in the correlation estimate requiring spread on one side. -/
@[expose] def base := Classical.choose slope

theorem base_pos : 1 ≤ base := (Classical.choose_spec slope).1

/-- One slope is enough: h bits can be spent conditioning on the first
input, and no hypothesis about the other frequencies is needed. -/
theorem pair {X Y : Type} [Fintype X] [Fintype Y]
    {n m h K T L e : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {f : Rows X n m} {b : Y → Word m}
    {M : X → Y → ℝ} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ K) (hl : 1 ≤ L)
    (hm : 2*m ≤ 2^e*K) (hr : base*h*T*L^2*e ≤ K)
    (hμ : Source μ 0) (hν : Source ν 0) (hb : Spread ν b (1/(20*(T:ℝ))))
    (hM : Profile M h L) (ξ : Word n) :
    |∑ x, ∑ y, if ξ ∈ exceptions μ (h+K) f x then 0 else
      μ x * ν y * M x y * phase (f x ξ) (b y)| ≤ 1/(2:ℝ)^h := by
  let E := univ.filter fun x => ξ ∉ exceptions μ (h+K) f x
  let G := fun x => ∑ y, ν y * M x y * phase (f x ξ) (b y)
  have cap : ∀ x ∈ E, marginalLaw μ (fun z => f z ξ) (f x ξ) ≤ 1/(2:ℝ)^(h+K) :=
    fun x hx => le_of_not_gt fun bad => (mem_filter.mp hx).2
      (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, bad⟩⟩)
  have top (x) : |G x| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ?_).trans hν.2.1.le)
    rw [abs_mul, Fourier.abs_phase, mul_one, abs_mul, abs_of_nonneg (hν.1 y)]
    exact mul_le_of_le_one_right (hν.1 y) (hM.1 x y)
  apply le_of_eq_of_le _ (restrict_light hμ E _ cap G top ?_)
  · unfold E G
    rw [sum_filter]
    apply congrArg abs
    refine sum_congr rfl fun x _ => ?_
    by_cases he : ξ ∈ exceptions μ (h+K) f x <;> simp [he, mul_sum, mul_assoc]
  · intro p hp ha
    have a := (Classical.choose_spec slope).2 ht hh hk hl hm hr hp hν ha hb hM
    simpa only [G, mul_sum, mul_assoc] using a

end PolylogExtractors.Vary

end

/-! ## Off the row-dependent cover the comparison holds for all separate weights -/

section

open Classical Finset
namespace PolylogExtractors.Vary

open Comparison Lift Thick

/-- The two uses of label entropy, for the union bound and for the
one-sided correlation estimate, share the same choice of K. -/
structure Room (n m J g h T L K e : ℕ) : Prop where
  lists : J*(n+(h+K))+h ≤ g
  precision : 1 ≤ h
  slope : 1 ≤ T
  label : 1 ≤ K
  rank : 1 ≤ L
  ratio : 2*m ≤ 2^e*K
  cost : base*h*T*L^2*e ≤ K

variable {X Y : Type} [Fintype X] [Fintype Y] {n s m J g h T L K e : ℕ}
  {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word s} {b : Y → Word m}
  {M : X → Y → ℝ} {U : X → Y → Word n} {B : Forms n s m}

theorem excludes (room : Room n m J g h T L K e)
    (hμ : Source μ 0) (hν : Source ν 0) (hb : Spread ν b (1/(20*(T:ℝ))))
    (hu : Chart μ ν a b U B) (hM : Profile M h L) :
    Excludes (exceptions μ (h+K) (row a B)) h (fun x y => μ x*ν y*M x y) U := by
  intro ξ u v h₁ h₂
  obtain ⟨u',v',h₃,h₄,he⟩ := hu ξ
  have ht := (hM.weights h₁ h₂).weights h₃ h₄
  have est := pair (f := row a B) room.slope room.precision room.label room.rank
    room.ratio room.cost hμ hν hb ht ξ
  refine le_of_eq_of_le (congrArg abs ?_) est
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rfl
  rcases (hμ.1 x).eq_or_lt with hx | hx
  · simp only [← hx, zero_mul]
  rcases (hν.1 y).eq_or_lt with hy | hy
  · simp only [← hy, mul_zero, zero_mul]
  rw [he x y hx hy, walsh]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end PolylogExtractors.Vary

end

/-! ## The product of the label threshold and the list budget -/

section

namespace PolylogExtractors.Vary

variable {c u t D p P L m : ℕ}

/-- The constants `c` and `u` control comparison sizes and bound the prefix length by `uP`. -/
@[expose] def overhead (c u : ℕ) := 8192*4*base*c^2*u*(32+c)

/-- Sufficient dimension to cover the label entropy threshold and the entire comparison list. -/
@[expose] def budget (c u P t D L : ℕ) := overhead c u * P * t^4 * indexLog t * D^3 * L^2

theorem overhead_pos (hc : 1 ≤ c) (hu : 1 ≤ u) : 1 ≤ overhead c u := by
  have := base_pos
  change 0 < overhead c u
  unfold overhead
  positivity

theorem budget_fits (ht : 1 ≤ t) (hp : p ≤ u*P) :
    denominator c t D * (base*(allowance c t*p)*(t*D)*L^2*exponent c t D) ≤
    budget c u P t D L := by
  let Z := 8192*D*base*(t*D)*L^2*exponent c t D
  calc
    _ = Z * (allowance c t ^ 2 * p) := by unfold Z denominator; ring
    _ ≤ Z * (4*c^2*t^3 * (u*P)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (allowance_sq c ht) hp)
    _ = _ := by unfold Z budget overhead exponent; ring

/-- The dimension `m` divided by `8192 * D * allowance c t`, rounded down. -/
@[expose] def threshold (c t D m : ℕ) := m / denominator c t D

theorem threshold_high (hc : 1 ≤ c) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hp : p ≤ u*P) (hm : budget c u P t D L ≤ m) :
    base*(allowance c t*p)*(t*D)*L^2*exponent c t D ≤ threshold c t D m := by
  have hd' : 0 < denominator c t D := Nat.mul_pos (Nat.mul_pos (by decide) hd) (allowance_pos hc ht)
  rw [threshold, Nat.le_div_iff_mul_le hd', Nat.mul_comm]
  exact (budget_fits ht hp).trans hm

end PolylogExtractors.Vary

end

/-! ## Integer rounding of the prescribed row threshold -/

section

namespace PolylogExtractors.Vary

variable {c u P t D L m n p : ℕ}

theorem exp_pos (c : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) : 1 ≤ exponent c t D :=
  Nat.mul_pos (Nat.mul_pos (by omega) hd) (log_pos ht)

theorem margin (c : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ D) (hl : 1 ≤ L)
    (hp : p ≤ u*P) :
    8192 * (allowance c t * p) ≤ budget c u P t D L ∧
    t*(allowance c t*p) ≤ base*(allowance c t*p)*(t*D)*L^2*exponent c t D := by
  have step : t*(allowance c t*p) ≤
      base*(allowance c t*p)*(t*D)*L^2*exponent c t D := by
    rw [Nat.mul_comm t (allowance c t*p)]
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ base_pos)
      (Nat.le_mul_of_pos_right _ hd)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hl)).trans
        (Nat.le_mul_of_pos_right _ (exp_pos c ht hd)))
  refine ⟨le_trans ?_ (budget_fits (c := c) (D := D) (L := L) ht hp), step⟩
  have hc : 1 ≤ c ∨ c = 0 := by omega
  rcases hc with hc | rfl
  · exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ hd).trans
      (Nat.le_mul_of_pos_right _ (allowance_pos hc ht))) ((Nat.le_mul_of_pos_left _ ht).trans step)
  simp [allowance]

theorem denominator_pos (hc : 1 ≤ c) (ht : 1 ≤ t) (hd : 1 ≤ D) : 1 ≤ denominator c t D :=
  Nat.mul_pos (Nat.mul_pos (by decide) hd) (allowance_pos hc ht)

theorem exp_fits (hc : 1 ≤ c) (ht : 1 ≤ t) (hd : 1 ≤ D)
    (hk : 1 ≤ threshold c t D m) (hn : n ≤ t*D*m) :
    2*n ≤ 2^exponent c t D*threshold c t D m := by
  have d := denominator_pos hc ht hd
  have small : m < denominator c t D * (threshold c t D m + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul d]
    exact Nat.lt_succ_self _
  calc
    2*n ≤ 2*(t*D*(denominator c t D * (2 * threshold c t D m))) :=
      Nat.mul_le_mul_left _ (hn.trans (Nat.mul_le_mul_left _ (small.le.trans
        (Nat.mul_le_mul_left _ (by omega)))))
    _ = 4*t*D*denominator c t D * threshold c t D m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (bound_exp c ht hd)

/-- Rank gap equal to four times the product of list allowance and label threshold. -/
@[expose] def gapSize (c t D m : ℕ) := 4*allowance c t*threshold c t D m

theorem gap_fits (c t D m : ℕ) : 2048*D*gapSize c t D m ≤ m := by
  rw [gapSize, show 2048*D*(4*allowance c t*threshold c t D m) =
    denominator c t D * threshold c t D m by unfold denominator; ring]
  exact Nat.mul_div_le _ _

end PolylogExtractors.Vary

end

/-! ## Rank loss under restriction of a nondegenerate pairing -/

section

namespace PolylogExtractors.Thick

open LinearMap Tower
open Module (finrank)

/-- Restriction to two images loses at most the sum of their codimensions. -/
theorem rank_restrict {s t n : ℕ} (L : Word s →ₗ[ZMod 2] Word n)
    (R : Word t →ₗ[ZMod 2] Word n) (B : Word n →ₗ[ZMod 2] Word n →ₗ[ZMod 2] ZMod 2)
    (U : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) (hU : ∀ x y, U x y = B (L x) (R y)) :
    finrank (ZMod 2) (range L) + finrank (ZMod 2) (range R) ≤ n + rank U := by
  let D := B.domRestrict (range L)
  let T := R.dualMap.comp D
  have hD : Function.Injective D := by
    rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    by_contra h
    obtain ⟨y, hy⟩ := hB x (fun e => h (Subtype.ext e))
    exact hy (DFunLike.congr_fun hx y)
  -- The left radical embeds in the annihilator of the right image.
  have hk : finrank (ZMod 2) (ker T) ≤ finrank (ZMod 2) (ker R.dualMap) := by
    rw [(Submodule.equivMapOfInjective D hD (ker T)).finrank_eq]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  have hT : U = T.comp L.rangeRestrict := LinearMap.ext fun x => LinearMap.ext (hU x)
  have hL : rank U + finrank (ZMod 2) (ker T) = finrank (ZMod 2) (range L) := by
    rw [rank, hT, range_comp_of_range_eq_top _ L.range_rangeRestrict]
    exact T.finrank_range_add_finrank_ker
  have hr := R.dualMap.finrank_range_add_finrank_ker
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    show finrank (ZMod 2) (Word n) = n by simp [Word]] at hr
  omega

/-- Each nonzero frequency of the field product polar obeys the same rank bound. -/
theorem rank_polar {s t j l : ℕ} (L : Word s →ₗ[ZMod 2] Word (deg j + deg j))
    (R : Word t →ₗ[ZMod 2] Word (deg j + deg j))
    (U : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2)
    {w : Word l} (hw : w ≠ 0) (hl : l ≤ deg j)
    (hU : ∀ x y, U x y = Pivot.dot w (Compression.polar j l (L x) (R y))) :
    finrank (ZMod 2) (range L) + finrank (ZMod 2) (range R) ≤ deg j + deg j + rank U := by
  have c := Compression.more j l
  let row (x : Word (deg j + deg j)) := AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun y => Pivot.dot w (Compression.polar j l x y))
      (fun y z => by rw [c.right, Pivot.add]))
  let B := AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' row (by
    intro x y
    apply LinearMap.ext
    intro z
    change Pivot.dot w (Compression.polar j l (x + y) z) = _
    rw [c.left, Pivot.add]
    rfl))
  refine rank_restrict L R B U ?_ hU
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  obtain ⟨y, hy⟩ := Compression.hit hl x hx (Pi.single i 1)
  refine ⟨y, ?_⟩
  change Pivot.dot w (Compression.polar j l x y) ≠ 0
  rw [hy, Pivot.delta]
  exact hi

end PolylogExtractors.Thick

end

/-! ## The polar pairing on tuples and its rank at a distinguished frequency -/

section

namespace PolylogExtractors.Thick

open Tower
open Module (finrank)

variable (i l r : ℕ) {s t : ℕ}

/-- Apply the polar pairing to corresponding blocks and concatenate the results. -/
@[expose] def batchPolar :
    Word (width r (deg i + deg i)) →ₗ[ZMod 2]
    Word (width r (deg i + deg i)) →ₗ[ZMod 2] Word (width r l) :=
  let P (x y : Word (width r (deg i + deg i))) :=
    Replace.batch fun j : Compression.Marks r =>
      Compression.polar i l (Replace.block j x) (Replace.block j y)
  let row (x) := AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (P x) (by
    intro y z
    simp only [P, Replace.block_add, (Compression.more i l).right]
    rfl))
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' row (by
    intro x y
    apply LinearMap.ext
    intro z
    change P (x + y) z = P x z + P y z
    simp only [P, Replace.block_add, (Compression.more i l).left]
    rfl))

variable (A : Word s →ₗ[ZMod 2] Word (width r (deg i + deg i)))
  (B : Word t →ₗ[ZMod 2] Word (width r (deg i + deg i)))

/-- Each frequency selects a bilinear form on the two input spaces. -/
@[expose] def cross : Word (width r l) →ₗ[ZMod 2] Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2 :=
  let P : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] Word (width r l) :=
    (batchPolar i l r).compl₁₂ A B
  { toFun := fun ξ => P.compr₂ (Flat.linear ξ)
    map_add' := fun ξ η => LinearMap.ext fun x => LinearMap.ext fun y =>
      dotProduct_add (P x y) ξ η
    map_smul' := fun c ξ => LinearMap.ext fun x => LinearMap.ext fun y =>
      dotProduct_smul c (P x y) ξ }

/-- Evaluate the frequency on the tuple of polar terms. -/
theorem cross_apply (ξ : Word (width r l)) (x : Word s) (y : Word t) :
    cross i l r A B ξ x y = Flat.linear ξ (Replace.batch fun j : Compression.Marks r =>
      Compression.polar i l (Replace.block j (A x)) (Replace.block j (B y))) := rfl

/-- Pulling a frequency back along the projection leaves just the distinguished pair. -/
theorem cross_original (ξ : Word l) (x : Word s) (y : Word t) :
    cross i l r A B (Flat.transpose (original r l) ξ) x y =
      Pivot.dot ξ (Compression.polar i l (original r (deg i + deg i) (A x))
        (original r (deg i + deg i) (B y))) := by
  have h : Flat.linear (Flat.transpose (original r l) ξ) =
      (Flat.linear ξ).comp (original r l) := by
        exact Flat.linear_coords ((Flat.linear ξ).comp (original r l))
  rw [cross_apply, h, LinearMap.comp_apply]
  have projection (U : Compression.Bundle r l) :
      original r l (Replace.batch U) = U none := Replace.block_batch U none
  rw [projection]
  have hd (x y : Word l) : Flat.linear x y = Pivot.dot x y := by
    simp [Flat.eval_linear, Pivot.dot, mul_comm]
  rw [hd]
  rfl

variable {i l r}

/-- The two distinguished images lose at most their combined codimension in polar rank. -/
theorem rank_cross {ξ : Word l} (hξ : ξ ≠ 0) (hl : l ≤ deg i) :
    finrank (ZMod 2) (LinearMap.range ((original r (deg i + deg i)).comp A)) +
      finrank (ZMod 2) (LinearMap.range ((original r (deg i + deg i)).comp B)) ≤
    deg i + deg i + rank (cross i l r A B (Flat.transpose (original r l) ξ)) :=
  rank_polar _ _ _ hξ hl (cross_original i l r A B ξ)

end PolylogExtractors.Thick

end
