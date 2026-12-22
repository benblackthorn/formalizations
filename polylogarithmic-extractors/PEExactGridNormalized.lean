module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import PEMarkingMarginal

public section
noncomputable section

/-! # Simultaneous control of every short history -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {ι X A D : Type} [Fintype ι]

/-- Every history with at most t sites leaves at most B failing choices. -/
@[expose] def historyRegular (test : X → Finset ι → ι → Prop) (B t : ℕ) (x : X) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → failures (test x S) ≤ B

/-- Encode a set of size at most t as a padded list of t sites. -/
theorem short_histories_card (ι : Type) [Fintype ι] (t : ℕ) :
    (univ.filter fun S : Finset ι => S.card ≤ t).card ≤ (1 + Fintype.card ι) ^ t := by
  let decode (x : Fin t → Option ι) := univ.filter fun i => ∃ j, x j = some i
  have h : (univ : Finset (Fin t → Option ι)).card = (1 + Fintype.card ι) ^ t := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option, add_comm]
  rw [← h]
  refine card_le_card_of_surjOn decode ?_
  intro S hS
  have hs : S.card ≤ t := (mem_filter.mp hS).2
  let x (j : Fin t) : Option ι :=
    if hj : j.val < S.card then some (S.equivFin.symm ⟨j.val, hj⟩).val else none
  refine ⟨x, mem_univ _, ?_⟩
  ext i
  simp only [decode, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    dsimp only [x] at hj
    split at hj
    · rename_i hj'
      rw [← Option.some.inj hj]
      exact (S.equivFin.symm ⟨j.val, hj'⟩).property
    · contradiction
  · intro hi
    let j := S.equivFin ⟨i, hi⟩
    refine ⟨⟨j.val, j.isLt.trans_le hs⟩, ?_⟩
    dsimp only [x]
    rw [dite_eq_left j.isLt]
    exact congrArg (fun z : S => some z.val) (S.equivFin.symm_apply_apply ⟨i, hi⟩)

variable [Fintype X] {p : X → ℝ} {B t k : ℕ}

private theorem history_union (hp : ∀ x, 0 ≤ p x) (test : X → Finset ι → ι → Prop) :
    wt p (univ.filter fun x => ¬ historyRegular test B t x) ≤
      ∑ S ∈ univ.filter (fun S : Finset ι => S.card ≤ t),
        wt p (univ.filter fun x => B < failures (test x S)) := by
  let T := univ.filter (fun S : Finset ι => S.card ≤ t)
  change _ ≤ ∑ S ∈ T, wt p (univ.filter fun x => B < failures (test x S))
  have eq (P : X → Prop) [DecidablePred P] :
      wt p (univ.filter P) = ∑ x, if P x then p x else 0 := by rw [wt, sum_filter]
  simp only [eq]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases h : historyRegular test B t x
  · rw [ite_eq_right (not_not.mpr h)]
    exact sum_nonneg fun _ _ => ite_nonneg (hp x) le_rfl
  rw [ite_eq_left h]
  unfold historyRegular at h
  push Not at h
  obtain ⟨S, hs, hx⟩ := h
  have hs' : S ∈ T :=
    mem_filter.mpr ⟨mem_univ _, hs⟩
  refine le_trans ?_ (single_le_sum (f := fun R =>
    if B < failures (test x R) then p x else 0)
    (fun _ _ => ite_nonneg (hp x) le_rfl) hs')
  rw [ite_eq_left hx]

variable [Fintype A] [Fintype D]
  {a : ι → X → A} {d : ι → X → D} {ca cd τ : ℝ}

-- If the event is nonempty, a failing site supplies an element of each alphabet.
-- Thus padding the history can only increase the cardinality bound.
private theorem history_padded (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ)
    (S : Finset ι) (hs : S.card ≤ t) :
    wt p (univ.filter fun x => B < failures (markTest p a d ca cd x S)) ≤
      τ + (Fintype.card A * Fintype.card D : ℝ) ^ t / 2 ^ (k / 2) := by
  have ht := tail.nonneg hp
  let bad := univ.filter fun x => B < failures (markTest p a d ca cd x S)
  change wt p bad ≤ _
  rcases bad.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, wt, sum_empty]
    positivity
  have hz : 0 < failures (markTest p a d ca cd x S) :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hx).2
  obtain ⟨i, _⟩ := card_pos.mp hz
  have hAD : (1 : ℝ) ≤ Fintype.card A * (Fintype.card D : ℝ) := by
    have ha := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a i x⟩)
    have hd := Fintype.card_pos_iff.mpr (show Nonempty D from ⟨d i x⟩)
    exact_mod_cast (show 1 ≤ Fintype.card A * Fintype.card D from Nat.mul_pos ha hd)
  exact (marked_history_mass hp tail S).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_right₀ hAD hs) (by positivity)))

/-- The probability of any exceptional short history, retaining the exact count of sets. -/
theorem marked_exception_sets (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ) (t : ℕ) :
    wt p (univ.filter fun x => ¬ historyRegular (markTest p a d ca cd) B t x) ≤
      (univ.filter (fun S : Finset ι => S.card ≤ t)).card *
        (τ + (Fintype.card A * Fintype.card D : ℝ) ^ t / 2 ^ (k / 2)) := by
  refine (history_union hp.1 _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun S hs => history_padded hp tail S (mem_filter.mp hs).2

/-- A single exceptional mass bound for all histories, in terms of the alphabet sizes. -/
theorem marked_exception_mass (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ) (t : ℕ) :
    wt p (univ.filter fun x => ¬ historyRegular (markTest p a d ca cd) B t x) ≤
      (1 + Fintype.card ι : ℝ) ^ t *
        (τ + (Fintype.card A * Fintype.card D : ℝ) ^ t / 2 ^ (k / 2)) := by
  have ht := tail.nonneg hp
  refine (marked_exception_sets hp tail t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast short_histories_card ι t

end PolylogExtractors.Amplify

end

/-! ## Counting supports of size at most `q` -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

/-- A padded list of `q` indices suffices to encode each retained monomial. -/
theorem sparse_count {I : Type} [Fintype I] (q : ℕ) :
    ((univ : Finset (Finset I)).filter (fun S => S.card ≤ q)).card ≤
      (Fintype.card I + 1) ^ q := by
  rw [Nat.add_comm (Fintype.card I) 1]
  exact Amplify.short_histories_card I q

end PolylogExtractors.Mosaic

end

/-! ## The Fourier budget of a truncated sum of products of cell hits -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {J : Type} [Fintype J] {d t : ℕ}

/-- One column uses at most one active frequency and at most 2^d
characters, each having coefficient at most one in absolute value. -/
theorem column (j : J) {f : Word d → ℝ} (hf : Weight f) :
    Spectrum (fun w : Row J d => f (w j)) 1 ((2:ℝ)^d) := by
  let r (z : Word d) (i : J) := if i = j then z else 0
  have size (z) : (active (r z)).card ≤ 1 := by
    refine (card_le_card (t := {j}) ?_).trans_eq (card_singleton j)
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (ite_eq_right (mt mem_singleton.mpr hn))
  have val (z : Word d) (w : Row J d) : character (r z) w = phase z (w j) := by
    unfold character
    rw [Fintype.prod_eq_single j]
    · simp [r]
    intro i hi
    simp [r, hi, phase, sign]
  have expand : (fun w : Row J d => f (w j)) =
      ∑ z, Thick.hat f z • character (r z) := by
    funext w
    rw [Thick.inversion f, Finset.sum_apply]
    exact sum_congr rfl fun z _ => by rw [Pi.smul_apply, smul_eq_mul, val]
  refine ⟨by positivity, fun L C _ h => ?_⟩
  rw [expand, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z : Word d, C := by
      refine sum_le_sum fun z _ => ?_
      rw [map_smul, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Thick.hat_abs hf z)).trans (h _ (size z))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]

/-- The hit count of a row. -/
@[expose] def rowCount (P : J → Word d → Prop) (w : Row J d) :=
  (univ.filter fun j => P j (w j)).card

/-- Charge a polynomial supported on subsets of at most t cells. -/
theorem hit_poly (P : J → Word d → Prop) (c : Finset J → ℝ) (hc : Weight c) :
    Spectrum (fun w : Row J d =>
      ∑ S ∈ (univ : Finset (Finset J)).filter (fun S => S.card ≤ t),
        c S * ∏ j ∈ S, if P j (w j) then (1:ℝ) else 0)
      t (((Fintype.card J : ℝ)+1)^t * ((2:ℝ)^d)^t) := by
  let b (j : J) (w : Row J d) : ℝ := if P j (w j) then 1 else 0
  have h (j : J) : Spectrum (b j) 1 ((2:ℝ)^d) :=
    column j (f := fun z => if P j z then 1 else 0) (by intro z; dsimp only; split <;> simp)
  let A := (univ : Finset (Finset J)).filter (fun S => S.card ≤ t)
  have one : 1 ≤ (2 : ℝ)^d := one_le_pow₀ one_le_two
  have monomial (S : Finset J) (hs : S ∈ A) :
      Spectrum (fun w => c S * ∏ j ∈ S, b j w) t (((2:ℝ)^d)^t) := by
    have hd := (mem_filter.mp hs).2
    refine ((Spectrum.product S h).scale (c S)).mono (by simpa only [mul_one] using hd) ?_
    exact (mul_le_of_le_one_left (by positivity) (hc S)).trans (pow_le_pow_right₀ one hd)
  refine (Spectrum.sum A monomial (by positivity)).mono le_rfl ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sparse_count (I := J) t) (by positivity)

end PolylogExtractors.Mosaic

end

/-! ## Truncated inclusion-exclusion for an empty row -/

section

namespace PolylogExtractors.Mosaic

open Finset

/-- The row polynomial at a count of `x` hits, truncated at degree `t`. -/
@[expose] def cut (t x : ℕ) : ℝ :=
  ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j * (Nat.choose x j : ℝ)

theorem cut_zero (t : ℕ) : cut t 0 = 1 := by
  simp [cut, sum_range_succ']

/-- Pascal's identity cancels consecutive terms, leaving the last term with negative sign. -/
theorem cut_spec {t x : ℕ} (ht : Odd t) (hx : 0 < x) :
    cut t x = -(Nat.choose (x - 1) t : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := x - 1) (m := t)
  rw [Nat.sub_add_cancel hx, ht.neg_one_pow, neg_one_mul] at h
  simpa only [cut, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) h

theorem cut_exact {t x : ℕ} (ht : Odd t) (hx : x ≤ t) :
    cut t x = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · rw [h, cut_zero, ite_eq_left rfl]
  have hp := Nat.pos_of_ne_zero h
  have hlt : x - 1 < t := (Nat.sub_lt hp Nat.one_pos).trans_le hx
  rw [cut_spec ht hp, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, neg_zero, ite_eq_right h]

theorem cut_error {t x : ℕ} (ht : Odd t) :
    |cut t x - (if x = 0 then (1 : ℝ) else 0)| ≤ (Nat.choose x t : ℝ) := by
  by_cases h : x = 0
  · rw [h, cut_zero, ite_eq_left rfl, sub_self, abs_zero]
    exact Nat.cast_nonneg _
  rw [cut_spec ht (Nat.pos_of_ne_zero h), ite_eq_right h, sub_zero, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.choose_le_choose t (Nat.sub_le _ _))

/-- Each degree counts the subsets of hits of that size. -/
theorem cut_expand {I : Type} [Fintype I] (b : I → Prop) [DecidablePred b] (t : ℕ) :
    cut t (univ.filter b).card =
      ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => S.card ≤ t),
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, if b i then (1 : ℝ) else 0) := by
  let hits := univ.filter b
  calc
    cut t hits.card = ∑ S ∈ hits.powerset with S.card ∈ range (t + 1),
        (-1 : ℝ) ^ S.card := by
      rw [cut, ← sum_fiberwise_eq_sum_filter' hits.powerset (range (t + 1)) card
        (fun j => (-1 : ℝ) ^ j)]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, nsmul_eq_mul', ← powersetCard_eq_filter, card_powersetCard]
    _ = _ := by
      simp only [prod_boole, mul_ite, mul_one, mul_zero, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [hits, mem_filter, mem_powerset, mem_range_succ_iff, Finset.subset_iff,
        mem_univ, true_and]
      exact and_comm

end PolylogExtractors.Mosaic

end

/-! ## The two row polynomials before normalization -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {J : Type} [Fintype J] {d a t : ℕ}

private theorem choose_expand (b : J → Prop) [DecidablePred b] (t : ℕ) :
    (Nat.choose (univ.filter b).card t : ℝ) =
      ∑ S ∈ (univ : Finset (Finset J)).filter (fun S => S.card ≤ t),
        (if S.card = t then (1:ℝ) else 0) * (∏ i ∈ S, if b i then (1:ℝ) else 0) := by
  calc
    _ = ∑ _S ∈ (univ.filter b).powersetCard t, (1:ℝ) := by simp
    _ = _ := by
      simp only [prod_boole, mul_ite, mul_zero, mul_one, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [mem_powersetCard, mem_filter, Finset.subset_iff, mem_univ, true_and]
      by_cases hs : S.card = t <;> simp [hs]

private theorem pay {P : Row J d → ℝ} (ha : 1 ≤ a) (hj : Fintype.card J ≤ 2^a)
    (hd : d ≤ 3*a) (hf : Spectrum P t (((Fintype.card J : ℝ)+1)^t * ((2:ℝ)^d)^t)) :
    Spectrum P t ((2:ℝ)^(5*a*t)) := by
  have add : (Fintype.card J : ℝ)+1 ≤ (2:ℝ)^(a+1) := by
    have pos : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show Fintype.card J + 1 ≤ 2^(a+1) by rw [pow_succ]; omega)
  refine hf.mono le_rfl ?_
  rw [← mul_pow, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right add (by positivity : 0 ≤ (2:ℝ)^d)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem cut_budget (P : J → Word d → Prop) (ha : 1 ≤ a) (hj : Fintype.card J ≤ 2^a)
    (hd : d ≤ 3*a) :
    Spectrum (fun w => cut t (rowCount P w)) t ((2:ℝ)^(5*a*t)) := by
  refine pay ha hj hd ?_
  unfold rowCount
  simp_rw [cut_expand]
  exact hit_poly P (fun S => (-1:ℝ)^S.card) (by intro S; simp)

theorem choose_budget (P : J → Word d → Prop) (ha : 1 ≤ a) (hj : Fintype.card J ≤ 2^a)
    (hd : d ≤ 3*a) :
    Spectrum (fun w => (Nat.choose (rowCount P w) t : ℝ)) t ((2:ℝ)^(5*a*t)) := by
  refine pay ha hj hd ?_
  unfold rowCount
  simp_rw [choose_expand]
  exact hit_poly P (fun S => if S.card = t then 1 else 0) (by intro S; dsimp only; split <;> simp)

end PolylogExtractors.Mosaic

end

/-! ## The common 2^(12at) Fourier budget for all three row tests -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {J : Type} [Fintype J] {d a t : ℕ} {π : ℝ}

/-- The normalized row score from the truncated polynomial for an empty row. -/
@[expose] def scoreRow (P : J → Word d → Prop) (t : ℕ) (π : ℝ) (w : Row J d) :=
  (π - cut t (rowCount P w)) / (1 - π)

private theorem normalized_cost (ha : 2 ≤ a) (ht : 1 ≤ t) (lo : 0 ≤ π) (hi : π ≤ 1/2) :
    |(1-π)⁻¹| * (|π| * 1 + (2:ℝ)^(5*a*t)) ≤ (2:ℝ)^(6*a*t) := by
  have inv : |(1-π)⁻¹| ≤ 2 := by
    have p : 0 < 1-π := by linarith
    rw [abs_of_pos (inv_pos.mpr p), inv_le_iff_one_le_mul₀ p]
    linarith
  rw [abs_of_nonneg lo, mul_one]
  have pos : 1 ≤ (2:ℝ)^(5*a*t) := one_le_pow₀ one_le_two
  calc
    _ ≤ 2 * (π + (2:ℝ)^(5*a*t)) := mul_le_mul_of_nonneg_right inv (by positivity)
    _ ≤ (2:ℝ)^2 * (2:ℝ)^(5*a*t) := by linarith
    _ ≤ _ := by
      rw [← pow_add]
      refine pow_le_pow_right₀ one_le_two ?_
      have : 2 ≤ a*t := ha.trans (Nat.le_mul_of_pos_right a ht)
      rw [mul_assoc, mul_assoc]
      omega

theorem normalized_budget (P : J → Word d → Prop) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hj : Fintype.card J ≤ 2^a) (hd : d ≤ 3*a) (lo : 0 ≤ π) (hi : π ≤ 1/2) :
    Spectrum (scoreRow P t π) t ((2:ℝ)^(6*a*t)) := by
  have h := ((Spectrum.one (J := J) (d := d)).scale π).mono (Nat.zero_le t) le_rfl
  have full := (h.sub (cut_budget P (by omega : 1 ≤ a) hj hd)).scale (1-π)⁻¹
  unfold scoreRow
  simpa only [mul_one, div_eq_inv_mul] using
    full.mono le_rfl (normalized_cost ha ht lo hi)

/-- The three tests needed for two paths and for a list of pivots. -/
@[expose] def RowTest (P : J → Word d → Prop) (t : ℕ) (π : ℝ) (F : Row J d → ℝ) :=
  F = scoreRow P t π ∨ F = (fun w => (scoreRow P t π w)^2) ∨
    F = (fun w => (Nat.choose (rowCount P w) t : ℝ))

theorem row_budget (P : J → Word d → Prop) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hj : Fintype.card J ≤ 2^a) (hd : d ≤ 3*a) (lo : 0 ≤ π) (hi : π ≤ 1/2)
    {F : Row J d → ℝ} (hF : RowTest P t π F) :
    Spectrum F (2*t) ((2:ℝ)^(12*a*t)) := by
  have hz := normalized_budget P ha ht hj hd lo hi
  rcases hF with rfl | rfl | rfl
  · exact hz.mono (by omega) (pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul_right t (by omega)))
  · simpa only [sq, two_mul, ← pow_add, ← add_mul, show 6+6 = (12:ℕ) from rfl]
      using hz.mul hz
  exact (choose_budget (t := t) P (by omega : 1 ≤ a) hj hd).mono (by omega)
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right t (by omega)))

end PolylogExtractors.Mosaic

end
