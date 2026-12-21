module

public import Mathlib.Data.Finset.SymmDiff
public import PEParityMarkWalsh

public section
noncomputable section

/-! # Centering a hit on a prescribed set of binary words -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {h : ℕ} {B : Finset (Word h)} {μ : ℝ} {y : Word h}

/-- The normalized deficit of the hit indicator relative to the uniform hit rate. -/
@[expose] def markCenter (μ : ℝ) (B : Finset (Word h)) (y : Word h) : ℝ :=
  (μ - if y ∈ B then 1 else 0) / (1 - μ)

theorem markCenter_miss (hy : y ∉ B) : markCenter μ B y = μ / (1 - μ) := by
  rw [markCenter, ite_eq_right hy, sub_zero]

theorem markCenter_hit (hμ : μ < 1) (hy : y ∈ B) : markCenter μ B y = -1 := by
  rw [markCenter, ite_eq_left hy, ← neg_sub, neg_div, div_self (sub_pos.mpr hμ).ne']

theorem markCenter_weight (hμ : 0 < μ) (hh : μ ≤ 1/2) (B : Finset (Word h)) :
    Weight (markCenter μ B) := by
  have hd : 0 < 1 - μ := by linarith
  intro y
  by_cases hy : y ∈ B
  · rw [markCenter_hit (by linarith) hy, abs_neg, abs_one]
  rw [markCenter_miss hy, abs_of_nonneg (div_nonneg hμ.le hd.le), div_le_iff₀ hd]
  linarith

theorem markCenter_mean (hb : (B.card : ℝ) = μ * 2^h) : avg (markCenter μ B) = 0 := by
  have hit : avg (fun y => if y ∈ B then (1 : ℝ) else 0) = μ := by
    rw [avg, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_one, TV.card_real, hb, mul_div_cancel_right₀ _ (by positivity)]
  unfold markCenter
  rw [Avg.div, Avg.sub, Avg.const, hit, sub_self, zero_div]

theorem markCenter_square_affine (hμ : μ < 1) (B : Finset (Word h)) (y : Word h) :
    markCenter μ B y ^ 2 = μ / (1 - μ) + (μ / (1 - μ) - 1) * markCenter μ B y := by
  by_cases hy : y ∈ B
  · rw [markCenter_hit hμ hy]
    ring
  rw [markCenter_miss hy]
  ring

theorem markCenter_square (hμ : μ < 1) (hb : (B.card : ℝ) = μ * 2^h) :
    avg (fun y => markCenter μ B y ^ 2) = μ / (1 - μ) := by
  simp_rw [markCenter_square_affine hμ B, Avg.add, Avg.const, Avg.cmul, markCenter_mean hb,
    mul_zero, add_zero]

end PolylogExtractors.Amplify

end

/-! ## Summing the pair bound over two subsets of sites -/

section

namespace PolylogExtractors.Amplify

open Finset
open scoped symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_choices (f g : ι → ℝ) :
    (∑ S : Finset ι, ∏ i, if i ∈ S then f i else g i) = ∏ i, (f i + g i) := by
  rw [prod_add f g, powerset_univ]
  apply sum_congr rfl
  intro S _
  rw [prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter]

private theorem pow_as_product (a : ℝ) (S : Finset ι) :
    a ^ S.card = ∏ i, if i ∈ S then a else 1 := by
  rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const_one, mul_one]

/-- First sum over the second path, keeping the first path fixed. -/
private theorem pair_row (S : Finset ι) (γ v : ℝ) :
    (∑ T : Finset ι, γ ^ (S ∆ T).card * (v + γ) ^ (S ∩ T).card) =
      ∏ i, if i ∈ S then v + γ + γ else γ + 1 := by
  let f := fun i => if i ∈ S then v + γ else γ
  let g := fun i => if i ∈ S then γ else 1
  calc
    _ = ∑ T : Finset ι, ∏ i, if i ∈ T then f i else g i := by
      apply sum_congr rfl
      intro T _
      rw [pow_as_product, pow_as_product, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
        simp [mem_symmDiff, f, g, hs, ht]
    _ = _ := by
      rw [sum_choices f g]
      apply prod_congr rfl
      intro i _
      by_cases hs : i ∈ S <;> simp [f, g, hs]

/-- The four membership choices at each site have weights 1, γ, γ and v + γ. -/
theorem masked_pair_sum (ι : Type) [Fintype ι] [DecidableEq ι] (γ v : ℝ) :
    (∑ S : Finset ι, ∑ T : Finset ι, γ ^ (S ∆ T).card * (v + γ) ^ (S ∩ T).card) =
      (1 + v + 3*γ) ^ Fintype.card ι := by
  simp_rw [pair_row]
  rw [sum_choices (fun _ : ι => v + γ + γ) (fun _ => γ + 1), prod_const, card_univ]
  rw [show v + γ + γ + (γ + 1) = 1 + v + 3*γ by ring]

/-- The majorant is nonnegative, so a restriction on either path can only reduce its sum. -/
theorem masked_pair_bound (A : Finset (Finset ι)) {γ v : ℝ} (hγ : 0 ≤ γ) (hv : 0 ≤ v) :
    (∑ S ∈ A, ∑ T ∈ A, γ ^ (S ∆ T).card * (v + γ) ^ (S ∩ T).card) ≤
      (1 + v + 3*γ) ^ Fintype.card ι := by
  rw [← masked_pair_sum ι]
  calc
    _ ≤ ∑ S ∈ A, ∑ T : Finset ι, γ ^ (S ∆ T).card * (v + γ) ^ (S ∩ T).card := by
      exact sum_le_sum fun _ _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => by positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ =>
      sum_nonneg fun _ _ => by positivity

end PolylogExtractors.Amplify

end

/-! ## Second moment of the truncated path score and mass of a missed list -/

section

namespace PolylogExtractors.Amplify

open Finset
open scoped symmDiff

variable {ι X : Type} [Fintype X] {μ γ : ℝ}

private theorem weighted_square {I : Type} (p : X → ℝ) (f : I → X → ℝ)
    (A : Finset I) (c : ℝ) :
    (∑ x, p x * (c * ∑ i ∈ A, f i x)^2) =
      c^2 * ∑ i ∈ A, ∑ j ∈ A, ∑ x, p x * f i x * f j x := by
  rw [sum_comm_cycle, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [← mul_sum, ← sum_mul]
  ring

/-- After cancellation of one copy of the normalization, the extra factor is at most
exp(3γn), which is at most two. -/
private theorem normalized_pairs {n : ℕ} (hμ : 0 < μ) (h₁ : μ < 1)
    (hγ : 0 ≤ γ) (hsize : 6*γ*n ≤ 1) :
    ((1 - μ)^n)^2 * (1 + μ / (1 - μ) + 3*γ)^n ≤ 2 * (1 - μ)^n := by
  have hd : 0 < 1 - μ := sub_pos.mpr h₁
  have hc : (1 - μ) * (1 + μ / (1 - μ)) = 1 := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hd.ne', sub_add_cancel]
  have hb : (1 - μ) * (1 + μ / (1 - μ) + 3*γ) ≤ Real.exp (3*γ) := by
    rw [mul_add, hc, add_comm]
    exact (add_le_add (mul_le_of_le_one_left (by positivity) (sub_le_self _ hμ.le))
      le_rfl).trans (Real.add_one_le_exp _)
  have he : Real.exp (3*γ)^n ≤ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    linarith only [hsize, Real.log_two_gt_d9]
  rw [sq, mul_assoc, ← mul_pow, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hb n).trans he) (by positivity)

variable [Fintype ι] {p : X → ℝ} {good : X → Finset ι → Prop} {z : ι → X → ℝ} {t : ℕ}

/-- Only pairs of paths of length at most t need a correlation estimate. -/
theorem masked_second_moment [DecidableEq ι] (hμ : 0 < μ) (h₁ : μ < 1)
    (hγ : 0 ≤ γ) (hsize : 6*γ*Fintype.card ι ≤ 1)
    (hpair : ∀ S T : Finset ι, S.card ≤ t → T.card ≤ t →
      |∑ x, p x * term good z S x * term good z T x| ≤
        γ ^ (S ∆ T).card * (μ / (1 - μ) + γ) ^ (S ∩ T).card) :
    (∑ x, p x * score good z t μ x ^ 2) ≤ 2 * (1 - μ)^Fintype.card ι := by
  unfold score
  rw [weighted_square]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (normalized_pairs hμ h₁ hγ hsize)
  refine le_trans ?_ (masked_pair_bound (univ.filter fun S : Finset ι => S.card ≤ t)
    hγ (div_nonneg hμ.le (sub_nonneg.mpr h₁.le)))
  exact sum_le_sum fun S hs => sum_le_sum fun T ht =>
    (le_abs_self _).trans (hpair S T (mem_filter.mp hs).2 (mem_filter.mp ht).2)

/-- Charge the exceptional set once. Elsewhere on the event the squared score
is at least one quarter. -/
theorem masked_event_bound {E B : X → Prop} [DecidablePred E] [DecidablePred B] {τ : ℝ}
    (hp : ∀ x, 0 ≤ p x)
    (hm : (∑ x, p x * score good z t μ x ^ 2) ≤ 2 * (1 - μ)^Fintype.card ι)
    (hE : ∀ x, E x → ¬B x → 1/2 ≤ score good z t μ x)
    (hB : (∑ x, if B x then p x else 0) ≤ τ) :
    (∑ x, if E x then p x else 0) ≤ 8 * (1 - μ)^Fintype.card ι + τ := by
  calc
    _ ≤ 4 * (∑ x, p x * score good z t μ x ^ 2) + ∑ x, if B x then p x else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      have hx := hp x
      have hq : 0 ≤ 4 * (p x * score good z t μ x ^ 2) := by positivity
      by_cases he : E x
      · rw [ite_eq_left he]
        by_cases hb : B x
        · rw [ite_eq_left hb]
          exact le_add_of_nonneg_left hq
        rw [ite_eq_right hb, add_zero, mul_left_comm]
        apply le_mul_of_one_le_right hx
        linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (hE x he hb) 2]
      rw [ite_eq_right he]
      exact add_nonneg hq (by split <;> positivity)
    _ ≤ _ := by linarith only [hm, hB]

end PolylogExtractors.Amplify

end

/-! ## Marked path pairs from parity bounds on the active sites -/

section

namespace PolylogExtractors.Amplify

open Classical Finset
open scoped symmDiff

variable {ι X : Type} [DecidableEq ι] [Fintype X] {h t : ℕ}
  {μ δ γ : ℝ} {p : X → ℝ} {good : X → Finset ι → Prop}
  {word : ι → X → Word h} {B : ι → Finset (Word h)}

/-- Parity estimates on the intersection of two path events, without normalizing.
Only the masks on the support U are constrained. -/
@[expose] def markedParity (p : X → ℝ) (good : X → Finset ι → Prop)
    (word : ι → X → Word h) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ S T : Finset ι, S.card ≤ t → T.card ≤ t →
    ∀ U ⊆ S ∪ T, U.Nonempty → ∀ r : ι → Word h, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, if good x S ∧ good x T then
        p x * ∏ i ∈ U, phase (r i) (word i x) else 0| ≤ δ ^ U.card

-- The test is squared precisely at sites visited on both paths.
private def pairTest (μ : ℝ) (B : ι → Finset (Word h)) (G : Finset ι) (i : ι) :
    Word h → ℝ :=
  if i ∈ G then fun y => markCenter μ (B i) y ^ 2 else markCenter μ (B i)

private theorem pairTest_weight (hμ : 0 < μ) (hh : μ ≤ 1/2) (G : Finset ι) (i : ι) :
    Weight (pairTest μ B G i) := by
  have hw := markCenter_weight hμ hh (B i)
  unfold pairTest
  split
  · intro y
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hw y) 2).trans_eq (one_pow _)
  exact hw

private theorem pairTest_product (S T : Finset ι) (y : ι → Word h) :
    (∏ i ∈ S, markCenter μ (B i) (y i)) * (∏ i ∈ T, markCenter μ (B i) (y i)) =
    ∏ i ∈ S ∪ T, pairTest μ B (S ∩ T) i (y i) := by
  have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have e := prod_ite_mem (S ∪ T) (S ∩ T) (fun i => markCenter μ (B i) (y i))
  rw [inter_eq_right.mpr sub] at e
  rw [← prod_union_inter, ← e, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S ∩ T <;> simp [pairTest, hi, sq]

private theorem pairTest_cost (hμ : 0 < μ) (hh : μ ≤ 1/2)
    (hb : ∀ i, ((B i).card : ℝ) = μ * 2^h) (S T : Finset ι) (γ : ℝ) :
    (∏ i ∈ S ∪ T, (|avg (pairTest μ B (S ∩ T) i)| + γ)) =
      γ ^ (S ∆ T).card * (μ / (1 - μ) + γ) ^ (S ∩ T).card := by
  have less : μ < 1 := by linarith
  have hv := div_nonneg hμ.le (sub_nonneg.mpr less.le)
  have e (i : ι) : |avg (pairTest μ B (S ∩ T) i)| + γ =
      if i ∈ S ∩ T then μ / (1 - μ) + γ else γ := by
    by_cases hi : i ∈ S ∩ T
    · simp only [pairTest, ite_eq_left hi, markCenter_square less (hb i), abs_of_nonneg hv]
    simp only [pairTest, ite_eq_right hi, markCenter_mean (hb i), abs_zero, zero_add]
  have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have cut : (S ∪ T) \ (S ∩ T) = S ∆ T := (symmDiff_eq_sup_sdiff_inf S T).symm
  simp only [e]
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr sub, ← sdiff_eq_filter,
    cut, prod_const, prod_const, mul_comm]

/-- The pair hypothesis of masked_second_moment for the normalized hit deficits. -/
theorem marked_pair_from_parity (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x ≤ 1)
    (hμ : 0 < μ) (hh : μ ≤ 1/2) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^h)
    (hd : 0 ≤ δ) (cost : δ * 2^h ≤ γ) (bias : markedParity p good word t δ)
    (S T : Finset ι) (hs : S.card ≤ t) (ht : T.card ≤ t) :
    |∑ x, p x * term good (fun i x => markCenter μ (B i) (word i x)) S x *
      term good (fun i x => markCenter μ (B i) (word i x)) T x| ≤
      γ ^ (S ∆ T).card * (μ / (1 - μ) + γ) ^ (S ∩ T).card := by
  let q (x : X) := if good x S ∧ good x T then p x else 0
  have mass : |∑ x, q x| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ total)
    refine sum_le_sum fun x _ => ?_
    unfold q
    split
    · exact (abs_of_nonneg (hp x)).le
    simpa using hp x
  have e (x : X) :
      p x * term good (fun i x => markCenter μ (B i) (word i x)) S x *
        term good (fun i x => markCenter μ (B i) (word i x)) T x =
      q x * ∏ i ∈ S ∪ T, pairTest μ B (S ∩ T) i (word i x) := by
    by_cases g : good x S <;> by_cases k : good x T <;> simp [term, q, g, k]
    rw [mul_assoc, pairTest_product S T (fun i => word i x)]
  simp only [e]
  refine le_trans ?_ (pairTest_cost hμ hh hb S T γ).le
  refine parity_product_bound _ (pairTest_weight hμ hh _) hd cost mass ?_
  intro U hu ne r hr
  simpa only [q, ite_mul, zero_mul] using bias S T hs ht U hu ne r hr

end PolylogExtractors.Amplify

end

/-! ## Joint histories and parity estimates on two paths -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {ι X Y : Type} {left : X → Finset ι → ι → Prop}
  {right : Y → Finset ι → ι → Prop} {x : X} {y : Y} {a b s t : ℕ}

/-- The two inputs apply their own tests to the same prefix. -/
@[expose] def bothChecks (left : X → Finset ι → ι → Prop)
    (right : Y → Finset ι → ι → Prop) (z : X × Y) (S : Finset ι) (i : ι) : Prop :=
  left z.1 S i ∧ right z.2 S i

theorem trace_both [LinearOrder ι] (z : X × Y) (S : Finset ι) :
    traceOK (bothChecks left right) z S ↔
      traceOK left z.1 S ∧ traceOK right z.2 S :=
  ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

/-- At each prefix a candidate can fail on either input. -/
theorem history_regular.both [Fintype ι] (hx : history_regular left a t x)
    (hy : history_regular right b t y) :
    history_regular (bothChecks left right) (a+b) t (x,y) := by
  intro S hS
  refine le_trans ?_ (Nat.add_le_add (hx S hS) (hy S hS))
  unfold failures
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have h := (mem_filter.mp hi).2
  by_cases hl : left x S i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun hr => h ⟨hl, hr⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl⟩)

variable [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

variable [LinearOrder ι] {h : ℕ} {word : ι → X → Y → Word h} {δ : ℝ}

/-- Tagged parity on the rectangle obtained by passing both paths on each input. -/
@[expose] def pairedParity (p : X → ℝ) (q : Y → ℝ)
    (left : X → Finset ι → ι → Prop) (right : Y → Finset ι → ι → Prop)
    (word : ι → X → Y → Word h) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ S T : Finset ι, S.card ≤ t → T.card ≤ t →
    ∀ U ⊆ S ∪ T, U.Nonempty → ∀ r : ι → Word h, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, ∑ y, if (traceOK left x S ∧ traceOK left x T) ∧
          (traceOK right y S ∧ traceOK right y T) then
        p x * q y * ∏ i ∈ U, phase (r i) (word i x y) else 0| ≤ δ ^ U.card

/-- View a pair of independent inputs as one sample in the Fourier estimate. -/
theorem pairedParity.marked (bias : pairedParity p q left right word t δ) :
    markedParity (fun z : X × Y => p z.1 * q z.2) (traceOK (bothChecks left right))
      (fun i z => word i z.1 z.2) t δ := by
  intro S T hs ht U hu ne r hr
  rw [Fintype.sum_prod_type]
  simpa only [trace_both, and_assoc, and_comm, and_left_comm] using bias S T hs ht U hu ne r hr

end PolylogExtractors.Amplify

end
