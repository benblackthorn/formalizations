module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import PEMultiPickSinglePath

public section
noncomputable section

/-! # Triangular expansion of a selector row monomial -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

variable {I : Type} [LinearOrder I]

/-- Eligibility at a row depends only on the earlier pivots. -/
@[expose] def ready (e : Finset I → I → Prop) (S : Finset I) (i : I) : Prop :=
  e (S.filter (· < i)) i

/-- The selected rows that are ineligible for the pivot set `T`. -/
@[expose] def exempt (e : Finset I → I → Prop) (S T : Finset I) : Finset I :=
  S.filter fun i => ¬ready e T i

private theorem ready_insert (e : Finset I → I → Prop) (T : Finset I) {i a : I} (h : i ≤ a) :
    ready e (insert a T) i ↔ ready e T i := by
  simp only [ready, filter_insert, ite_eq_right (not_lt.mpr h)]

private def rowFactor (M P : I → ℝ) (e : Finset I → I → Prop) (T : Finset I) (i : I) : ℝ :=
  if i ∈ T then (if ready e T i then M i - P i else 0)
  else if ready e T i then P i else M i

-- At the largest row the two choices have identical factors on all earlier rows.
private theorem expand_rows (M P : I → ℝ) (e : Finset I → I → Prop) (S : Finset I) :
    (∏ i ∈ S, M i) = ∑ T ∈ S.powerset, ∏ i ∈ S, rowFactor M P e T i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have fresh : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [prod_insert fresh, ih, mul_sum, sum_powerset_insert fresh, ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    have earlier : (∏ i ∈ S, rowFactor M P e (insert a T) i) =
        ∏ i ∈ S, rowFactor M P e T i := by
      refine prod_congr rfl fun i hi => ?_
      have h := ha i hi
      simp only [rowFactor, mem_insert, h.ne, false_or, ready_insert e T h.le]
    have last : rowFactor M P e T a + rowFactor M P e (insert a T) a = M a := by
      have hat : a ∉ T := fun h => fresh (mem_powerset.mp hT h)
      rw [rowFactor, rowFactor, ite_eq_right hat, ite_eq_left (mem_insert_self a T)]
      simp only [ready_insert e T (le_refl a)]
      by_cases h : ready e T a
      · rw [ite_eq_left h, ite_eq_left h, add_comm, sub_add_cancel]
      · rw [ite_eq_right h, ite_eq_right h, add_zero]
    rw [prod_insert fresh, prod_insert fresh, earlier, ← add_mul, last]

-- Only the prescribed exempt set can contribute. An ineligible pivot kills the product.
private theorem separate_rows (M P : I → ℝ) (e : Finset I → I → Prop)
    {S T : Finset I} (hT : T ⊆ S) :
    (∏ i ∈ S, rowFactor M P e T i) =
      ∑ U ∈ S.powerset, if U = exempt e S T ∧ Disjoint U T then
        (∏ i ∈ S \ (T ∪ U), P i) * (∏ i ∈ T, (M i - P i)) * (∏ i ∈ U, M i) else (0 : ℝ) := by
  have hU : exempt e S T ⊆ S := filter_subset _ _
  have memU (i : I) : i ∈ exempt e S T ↔ i ∈ S ∧ ¬ready e T i := mem_filter
  rw [sum_eq_single_of_mem (exempt e S T) (mem_powerset.mpr hU)]
  · by_cases hd : Disjoint (exempt e S T) T
    · rw [ite_eq_left (And.intro (rfl : exempt e S T = exempt e S T) hd),
        ← prod_sdiff (union_subset hT hU), prod_union hd.symm, ← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · refine prod_congr rfl fun i hi => ?_
        obtain ⟨his, hout⟩ := mem_sdiff.mp hi
        have hit : i ∉ T := fun h => hout (mem_union.mpr (.inl h))
        have hr : ready e T i := by
          by_contra h
          exact hout (mem_union.mpr (.inr ((memU i).mpr ⟨his, h⟩)))
        rw [rowFactor, ite_eq_right hit, ite_eq_left hr]
      · refine prod_congr rfl fun i hi => ?_
        have hr : ready e T i := by
          by_contra h
          exact disjoint_left.mp hd ((memU i).mpr ⟨hT hi, h⟩) hi
        rw [rowFactor, ite_eq_left hi, ite_eq_left hr]
      · refine prod_congr rfl fun i hi => ?_
        rw [rowFactor, ite_eq_right (disjoint_left.mp hd hi), ite_eq_right ((memU i).mp hi).2]
    · simp only [hd, and_false, ite_false]
      obtain ⟨i, hi, hit⟩ := Finset.not_disjoint_iff.mp hd
      refine prod_eq_zero (hT hit) ?_
      rw [rowFactor, ite_eq_left hit, ite_eq_right ((memU i).mp hi).2]
  · intro U _ hne
    exact ite_eq_right fun h => hne h.1

/-- Expand in row order and retain only terms below both cardinality bounds. -/
theorem tree (M P : I → ℝ) (e : Finset I → I → Prop) (S : Finset I) (u v : ℕ)
    (hp : ∀ T ∈ S.powerset, (∀ i ∈ T, ready e T i ∧ M i ≠ P i) → T.card < u)
    (hx : ∀ T ∈ S.powerset, T.card < u → ∀ U ∈ S.powerset,
      (∀ i ∈ U, ¬ready e T i ∧ M i ≠ 0) → U.card < v) :
    (∏ i ∈ S, M i) =
      ∑ T ∈ S.powerset.filter (fun T => T.card < u),
        ∑ U ∈ S.powerset.filter (fun U => U.card < v),
          if U = exempt e S T ∧ Disjoint U T then
            (∏ i ∈ S \ (T ∪ U), P i) * (∏ i ∈ T, (M i - P i)) * (∏ i ∈ U, M i) else (0 : ℝ) := by
  rw [expand_rows M P e, ← sum_filter_of_ne _ (p := fun T : Finset I => T.card < u)]
  · refine sum_congr rfl fun T hT => ?_
    obtain ⟨ht, hcard⟩ := mem_filter.mp hT
    rw [separate_rows M P e (mem_powerset.mp ht)]
    symm
    refine sum_filter_of_ne fun U hU hn => ?_
    split at hn
    · next h =>
      have nonzero := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
      refine hx T ht hcard U hU fun i hi => ⟨?_, nonzero i hi⟩
      rw [h.1, exempt, mem_filter] at hi
      exact hi.2
    · exact (hn rfl).elim
  · intro T hT hn
    refine hp T hT fun i hi => ?_
    have h := prod_ne_zero_iff.mp hn i (mem_powerset.mp hT hi)
    rw [rowFactor, ite_eq_left hi] at h
    split at h
    · next hr => exact ⟨hr, sub_ne_zero.mp h⟩
    · exact (h rfl).elim

end PolylogExtractors.Mosaic

end

/-! ## Product probabilities and finite unions of candidate paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {X Y I : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {D E : X → Y → Prop} {F : I → X → Y → Prop}

/-- Mass of event `D` under the independent input laws `p` and `q`. -/
@[expose] def chance (p : X → ℝ) (q : Y → ℝ) (D : X → Y → Prop) : ℝ :=
  ∑ x, p x * ∑ y, q y * if D x y then 1 else 0

theorem chance_add (hp : Source p 0) (hq : Source q 0) (D E : X → Y → Prop) :
    chance p q (fun x y => D x y ∨ E x y) ≤ chance p q D + chance p q E := by
  unfold chance
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hp.1 x)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  by_cases d : D x y <;> by_cases e : E x y <;> norm_num [d,e]

theorem chance_mono (hp : Source p 0) (hq : Source q 0) (h : ∀ x y, D x y → E x y) :
    chance p q D ≤ chance p q E := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hq.1 y)) (hp.1 x)
  by_cases a : D x y
  · rw [ite_eq_left a, ite_eq_left (h x y a)]
  rw [ite_eq_right a]
  exact ite_nonneg zero_le_one le_rfl

theorem chance_family (hp : Source p 0) (hq : Source q 0) {S : Finset I}
    {b : ℝ} (cost : ∀ i ∈ S, chance p q (F i) ≤ b) :
    chance p q (fun x y => ∃ i ∈ S, F i x y) ≤ S.card * b := by
  refine le_trans (b := ∑ i ∈ S, chance p q (F i)) ?_
    ((sum_le_sum cost).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  unfold chance
  rw [sum_comm (s := S)]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, sum_comm (s := S)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hp.1 x)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  have pos : ∀ i ∈ S, 0 ≤ if F i x y then (1:ℝ) else 0 :=
    fun _ _ => ite_nonneg zero_le_one le_rfl
  split
  · next h =>
    obtain ⟨i,hi,e⟩ := h
    exact le_trans (le_of_eq (ite_eq_left e).symm) (single_le_sum pos hi)
  exact sum_nonneg pos

theorem chance_exact [Fintype I] {F : Finset I → X → Y → Prop} {u : ℕ} {b : ℝ}
    (hp : Source p 0) (hq : Source q 0) (cost : ∀ i, i.card = u → chance p q (F i) ≤ b) :
    chance p q (fun x y => ∃ U : Finset I, U.card = u ∧ F U x y) ≤
      ((Fintype.card I).choose u : ℝ)*b := by
  have h := chance_family (F := F) (S := powersetCard u univ) hp hq
    (fun i hi => cost i (mem_powersetCard.mp hi).2)
  rw [card_powersetCard, card_univ] at h
  exact (chance_mono hp hq (fun _ _ ⟨U,hu,f⟩ =>
    ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hu⟩,f⟩)).trans h

end PolylogExtractors.Mosaic

end

/-! ## The weight restricted to a passing rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Boxes Amplify

variable {I X Y : Type} [LinearOrder I] [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {t : ℕ} {S : Finset X} {T : Finset Y}

theorem restricted_one (hp : Source p 0) (hq : Source q 0) :
    |onBox p q (S,T) (fun _ _ => 1)| ≤ 2 := by
  change |boxMass p q (S,T)| ≤ 2
  rw [side_product,abs_of_nonneg (mul_nonneg (nn hp.1 S) (nn hq.1 T))]
  exact (mul_le_of_le_one_left (nn hq.1 T)
    ((up hp.1 (subset_univ S)).trans_eq hp.2.1)).trans
    (((up hq.1 (subset_univ T)).trans_eq hq.2.1).trans one_le_two)

theorem restricted_event (hp : Source p 0) (hq : Source q 0)
    (left : X → Finset I → I → Prop) (right : Y → Finset I → I → Prop)
    (U : Finset I) (c : X → Y → I → ℕ) :
    chance p q (fun x y => ∀ i ∈ U, ready (bothChecks left right (x,y)) U i ∧ t < c x y i) ≤
      ∑ z, restrictedWeight p q (crossing left U U) (crossing right U U) z *
        ∏ i ∈ U, (Nat.choose (c z.1 z.2 i) t : ℝ) := by
  simp only [chance,Fintype.sum_prod_type,mul_sum,← mul_assoc]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have nn := mul_nonneg (hp.1 x) (hq.1 y)
  unfold restrictedWeight
  split
  · next h =>
    have passes : traceOK (bothChecks left right) (x,y) U := fun i hi => (h i hi).1
    obtain ⟨hx,hy⟩ := (trace_both _ _).mp passes
    simp only [crossing,mem_filter,mem_univ,hx,hy,true_and,ite_true,mul_one]
    exact le_mul_of_one_le_right nn (one_le_prod₀ fun i hi =>
      Nat.one_le_cast.mpr (Nat.choose_pos (h i hi).2.le))
  rw [mul_zero]
  exact mul_nonneg (ite_nonneg (ite_nonneg nn le_rfl) le_rfl)
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

end PolylogExtractors.Mosaic.Joint

end

/-! ## All sparse row parities on one passing path -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
  [LinearOrder I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {e f l m d a t : ℕ}
  {P U : Finset I} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f} {A : J → B → K}
  {π : Word f →ₗ[𝔽] K} {tag : Slot I J B → Word (e/2)}

theorem sparse_path (hc : MaskTagCorrelation l mul c)
    (hA : Spreads A m) (enc : K ≃ₗ[𝔽] Word d) (onto : Function.Surjective π)
    (size : 100*(m:ℝ) ≤ tagSlack*Fintype.card B) (he : e ≤ 2*f*l)
    (hk : P.card * Fintype.card B ≤ 2^(2*a)) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (room : 2*(P.card*Fintype.card B) ≤ 2^(e/2))
    (same : ∀ i j, tag i = tag j → i.2 = j.2) (hp : Source p 0) (hq : Source q 0)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    (pos : 1 ≤ Fintype.card B) :
    RowControl (restrictedWeight p q (crossing (rowChecks p x) P P)
        (crossing (rowChecks q y) P P))
      (fun i z => readGrid mul c A enc π tag (x z.1 + y z.2) i)
      P m 2 (rowError (Fintype.card B) e) := by
  intro U sub r hr
  rw [restricted_eq]
  rcases U.eq_empty_or_nonempty with h|h
  · simp only [h,card_empty,pow_zero,mul_one,prod_empty]
    exact restricted_one hp hq
  have le := Nat.mul_le_mul_right (Fintype.card B) (card_le_card sub)
  exact single_path hc hA enc onto size he (le.trans hk) wide
    ((Nat.mul_le_mul_left 2 le).trans room) same hp hq x y
    (crossing_caps x hp (Or.inl sub)) (crossing_caps y hq (Or.inl sub))
    (Nat.mul_pos (card_pos.mpr h) pos) r hr

end PolylogExtractors.Mosaic.Joint

end

/-! ## A prescribed list of pivots costs one binomial tail per row -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [Field K] [Algebra 𝔽 K] [Fintype K]
  [LinearOrder I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
  [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {e f l m d a t : ℕ}
  {P U : Finset I} {mul : Word f → Word f → Word f}
  {c : Word (e/2) → Word e → Word f} {A : J → B → K}
  {π : Word f →ₗ[𝔽] K} {tag : Slot I J B → Word (e/2)}

open Amplify

theorem sparse_pivot {ε γ : ℝ} {hit : I → J → Word d → Prop}
    (spec : RowLaw hit a t (Fintype.card B) e ε γ)
    (hc : MaskTagCorrelation l mul c)
    (hA : Spreads A (2*t)) (enc : K ≃ₗ[𝔽] Word d) (onto : Function.Surjective π)
    (size : 100*((2*t:ℕ):ℝ) ≤ tagSlack*Fintype.card B) (he : e ≤ 2*f*l)
    (hk : P.card * Fintype.card B ≤ 2^(2*a)) (wide : 318*(a:ℝ) ≤ tagSlack*e)
    (room : 2*(P.card*Fintype.card B) ≤ 2^(e/2))
    (same : ∀ i j, tag i = tag j → i.2 = j.2) (hp : Source p 0) (hq : Source q 0)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    (pos : 1 ≤ Fintype.card B) :
    chance p q (fun u v => ∀ i ∈ P,
      ready (bothChecks (rowChecks p x) (rowChecks q y) (u,v)) P i ∧
        t < rowCount (hit i) (readGrid mul c A enc π tag (x u + y v) i)) ≤
      (2*γ)^P.card * 2 := by
  have ctrl := sparse_path hc hA enc onto size he hk wide room same hp hq x y pos
  let F (i : I) (w : Row J d) := (Nat.choose (rowCount (hit i) w) t : ℝ)
  have ht : 1 ≤ t := by have := spec.large; have := spec.bits; omega
  have nn : 0 ≤ rowError (Fintype.card B) e := by unfold rowError; positivity
  have key := ctrl.product F (fun i =>
    row_budget (hit i) spec.bits ht spec.alphabet.le spec.width spec.positive.le spec.small
      (show RowTest (hit i) t ε (F i) from Or.inr (Or.inr rfl))) nn (by norm_num)
  refine (restricted_event hp hq (rowChecks p x) (rowChecks q y) P
    (fun u v i => rowCount (hit i) (readGrid mul c A enc π tag (x u + y v) i))).trans
    ((le_abs_self _).trans (key.trans ?_))
  rw [← prod_const]
  refine mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_) (by norm_num)
  rw [two_mul]
  exact add_le_add (spec.choose i) spec.loss

end PolylogExtractors.Mosaic.Joint

end

/-! ## Removing one batch of failed factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R X Y : Type} [DecidableEq R] {M : R → X → Y → ℂ} {q m b k L : ℕ}
  {valid : X → Y → Prop} {bad : R → X → Y → Prop}

/-- The numerical batch is fixed. Only its matching record is communicated. -/
@[expose] def Step (M : R → X → Y → ℂ) (valid : X → Y → Prop) (B : Finset R)
    (m b : ℕ) : Prop :=
  ∃ (A : Type) (W : Finset A) (U : A → Finset R) (C : A → X → Y → ℂ),
    W.card ≤ 2^b ∧ (∀ a ∈ W, U a ⊆ B ∧ m ≤ (U a).card ∧ Price 0 (C a)) ∧
    ∀ S, B ⊆ S → ∀ x y, valid x y →
      (∑ a ∈ W, C a x y * ∏ i ∈ S \ U a, M i x y) = ∏ i ∈ S, M i x y

/-- One expansion works on every pair on which all positions are failed.
The guard can include the distinctness requirement and earlier conditions. -/
@[expose] def patchable (M : R → X → Y → ℂ) (valid : X → Y → Prop)
    (bad : R → X → Y → Prop) (L : ℕ) (S : Finset R) : Prop :=
  ∃ G : X → Y → ℂ, Price L G ∧ ∀ x y, valid x y → (∀ i ∈ S, bad i x y) →
    G x y = ∏ i ∈ S, M i x y

variable [Fintype X] [Fintype Y]

theorem patch (base : ∀ S : Finset R, S.card < q → patchable M valid bad L S)
    (step : ∀ B : Finset R, B.card = q →
      Step M (fun x y => valid x y ∧ ∀ i ∈ B, bad i x y) B m b)
    (k : ℕ) (S : Finset R) (h : S.card < q + k*m) :
    patchable M valid bad (k*b+L) S := by
  induction k generalizing S with
  | zero =>
    simpa only [zero_mul,zero_add] using base S (by simpa using h)
  | succ k ih =>
    by_cases hs : S.card < q
    · obtain ⟨G,hG,eq⟩ := base S hs
      exact ⟨G,hG.mono (Nat.le_add_left _ _),eq⟩
    obtain ⟨B,sub,card⟩ := exists_subset_card_eq (le_of_not_gt hs)
    obtain ⟨A,W,U,C,cost,parts,eq⟩ := step B card
    have fits (a : A) (ha : a ∈ W) : (S \ U a).card < q + k*m := by
      obtain ⟨hu,hm,_⟩ := parts a ha
      rw [card_sdiff_of_subset (hu.trans sub)]
      have ht := card_le_card (hu.trans sub)
      rw [Nat.succ_mul] at h
      omega
    unfold patchable at ih
    choose! H price val using fun a ha => ih _ (fits a ha)
    rw [Nat.succ_mul,add_comm (k*b),add_assoc]
    refine ⟨_, Price.sum W (fun a x y => C a x y * H a x y) cost ?_,?_⟩
    · intro a ha
      simpa only [zero_add] using (parts a ha).2.2.mul (price a ha)
    intro x y ok all
    rw [← eq S sub x y ⟨ok,fun i hi => all i (sub hi)⟩]
    exact sum_congr rfl fun a ha => congrArg (C a x y * ·)
      (val a ha x y ok (fun i hi => all i (mem_sdiff.mp hi).1))

end PolylogExtractors.Mosaic.Joint

end
