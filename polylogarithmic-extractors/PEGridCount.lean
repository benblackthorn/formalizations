module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PEExactGridNormalized

public section
noncomputable section

/-! # Comparison on a pair of passing row paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {X I J : Type} [Fintype X] [Fintype J] {d a t : ℕ}
    {C δ π : ℝ} {p : X → ℝ} {w : I → X → Row J d} {A : Finset I}

/-- A penalty for each active row, with a bound on the number of
active columns within that row. Include the empty support. -/
@[expose] def RowControl (p : X → ℝ) (w : I → X → Row J d) (A : Finset I)
    (t : ℕ) (C δ : ℝ) : Prop :=
  ∀ U ⊆ A, ∀ r : I → Row J d, (∀ i ∈ U, r i ≠ 0 ∧ (active (r i)).card ≤ t) →
    |∑ x, p x * ∏ i ∈ U, character (r i) (w i x)| ≤ C * δ ^ U.card

private theorem RowControl.twist [DecidableEq I] {i : I} (hi : i ∉ A)
    (hb : RowControl p w (insert i A) t C δ) {s : Row J d}
    (hs : s ≠ 0) (ht : (active s).card ≤ t) :
    RowControl (fun x => p x * character s (w i x)) w A t (C * δ) δ := by
  intro U hu r hr
  have fresh : i ∉ U := fun h => hi (hu h)
  let v (j : I) := if j = i then s else r j
  have eq (j : I) (hj : j ∈ U) : v j = r j :=
    ite_eq_right (show j ≠ i from fun e => fresh (e ▸ hj))
  have nz : ∀ j ∈ insert i U, v j ≠ 0 ∧ (active (v j)).card ≤ t := by
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · simpa [v] using And.intro hs ht
    rw [eq j h]
    exact hr j h
  have b := hb (insert i U) (insert_subset_insert i hu) v nz
  have e (x : X) : p x * (∏ j ∈ insert i U, character (v j) (w j x)) =
      p x * character s (w i x) * ∏ j ∈ U, character (r j) (w j x) := by
    rw [prod_insert fresh, show v i = s from ite_eq_left rfl, ← mul_assoc]
    refine congrArg (p x * character s (w i x) * ·) ?_
    exact prod_congr rfl fun j hj => by rw [eq j hj]
  simp only [e, card_insert_of_notMem fresh, pow_succ', ← mul_assoc] at b
  exact b

variable [DecidableEq J]

theorem RowControl.product (hb : RowControl p w A t C δ)
    (F : I → Row J d → ℝ) {B : ℝ} (hf : ∀ i, Spectrum (F i) t B)
    (hd : 0 ≤ δ) (hc : 0 ≤ C) :
    |∑ x, p x * ∏ i ∈ A, F i (w i x)| ≤ (∏ i ∈ A, (|avg (F i)| + B*δ)) * C := by
  induction A using Finset.induction_on generalizing p C with
  | empty => simpa using hb ∅ (empty_subset _) 0 (by simp)
  | @insert i A hi ih =>
    let q (x : X) := p x * ∏ j ∈ A, F j (w j x)
    have e (x : X) : p x * (∏ j ∈ insert i A, F j (w j x)) = q x * F i (w i x) := by
      rw [prod_insert hi]
      unfold q
      ac_rfl
    have rest : RowControl p w A t C δ := fun U hU => hb U (hU.trans (subset_insert _ _))
    have hb0 := (hf i).1
    simp only [e]
    rw [prod_insert hi, mul_assoc]
    refine single_row q (w i) (hf i) (by positivity) hd (ih rest hc) ?_
    intro r hr ht
    have key := ih (hb.twist hi hr ht) (mul_nonneg hc hd)
    rw [mul_assoc]
    exact le_trans (le_of_eq (congrArg abs (sum_congr rfl
      fun x _ => mul_right_comm (p x) _ (character r (w i x))))) key

/-- The sparse row comparison, uniform over all three tests. -/
theorem row_comparison (P : I → J → Word d → Prop) (F : I → Row J d → ℝ)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hj : Fintype.card J ≤ 2^a) (hd : d ≤ 3*a)
    (lo : 0 ≤ π) (hi : π ≤ 1/2) (hf : ∀ i, RowTest (P i) t π (F i))
    (hδ : 0 ≤ δ) {γ : ℝ} (loss : (2:ℝ)^(12*a*t)*δ ≤ γ)
    (hb : RowControl p w A (2*t) 1 δ) :
    |∑ x, p x * ∏ i ∈ A, F i (w i x)| ≤ ∏ i ∈ A, (|avg (F i)| + γ) := by
  have b := hb.product F (fun i => row_budget (P i) ha ht hj hd lo hi (hf i)) hδ zero_le_one
  rw [mul_one] at b
  exact b.trans (prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ _ => add_le_add_right loss _))

end PolylogExtractors.Mosaic

end

/-! ## The sparse Fourier comparison on a pair of passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes
local notation "𝔽" => ZMod 2

variable {I J B K X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y}

/-- Product weight on the selected rectangle, extended by zero outside it. -/
@[expose] def Joint.restrictedWeight (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (T : Finset Y)
    (z : X × Y) : ℝ :=
  if z.1 ∈ S then if z.2 ∈ T then p z.1 * q z.2 else 0 else 0

theorem Joint.restricted_eq (F : X × Y → ℝ) :
    (∑ z, Joint.restrictedWeight p q S T z * F z) = onBox p q (S,T) (fun x y => F (x,y)) := by
  rw [Fintype.sum_prod_type]
  simp only [onBox, Joint.restrictedWeight]
  rw [← sum_subset (subset_univ S) (f := fun x => ∑ y,
    (if x ∈ S then if y ∈ T then p x * q y else 0 else 0) * F (x,y))
      (by intro x _ hx; simp [hx])]
  refine sum_congr rfl fun x hx => ?_
  simp only [hx, ↓reduceIte, ite_mul, zero_mul, ← sum_filter]
  simp

variable [Field K] [Algebra 𝔽 K] [Fintype K] [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] {e f l d t a : ℕ} {M : Mixer I J B K e f l d}
    {P Q A : Finset I} {π γ : ℝ}

/-- For each retained row one may independently choose the truncated
test, its square, or the top binomial term. -/
theorem Mixer.Good.compare (good : M.Good (2*t)) (hp : Source p 0) (hq : Source q 0)
    (x : X → Slot I J B → Site e f l) (y : Y → Slot I J B → Site e f l)
    (caps : ∀ R : Finset I, R ⊆ P ∨ R ⊆ Q →
      BundleCaps p S (bundles J B R) x ∧ BundleCaps q T (bundles J B R) y)
    (sub : A ⊆ P ∪ Q) (hit : I → J → Word d → Prop) (F : I → Row J d → ℝ)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hj : Fintype.card J ≤ 2^a) (hd : d ≤ 3*a)
    (lo : 0 ≤ π) (hi : π ≤ 1/2) (hf : ∀ i, RowTest (hit i) t π (F i))
    (loss : (2:ℝ)^(12*a*t) * rowError (Fintype.card B) e ≤ γ) :
    |onBox p q (S,T) (fun u v =>
      ∏ i ∈ A, F i (M.eval (x u + y v) i))| ≤ ∏ i ∈ A, (|avg (F i)| + γ) := by
  let w (i : I) (z : X × Y) := M.eval (x z.1 + y z.2) i
  have pos : 0 ≤ rowError (Fintype.card B) e := by unfold rowError; positivity
  have base : RowControl (Joint.restrictedWeight p q S T) w A (2*t) 1
      (rowError (Fintype.card B) e) := by
    intro U inc r hr
    rw [Joint.restricted_eq, one_mul]
    rcases U.eq_empty_or_nonempty with h|h
    · simp only [h, card_empty, pow_zero, prod_empty]
      change |boxMass p q (S,T)| ≤ 1
      rw [side_product, abs_of_nonneg (mul_nonneg (nn hp.1 S) (nn hq.1 T))]
      exact (mul_le_of_le_one_left (nn hq.1 T)
        ((up hp.1 (subset_univ S)).trans_eq hp.2.1)).trans
        ((up hq.1 (subset_univ T)).trans_eq hq.2.1)
    exact good.box hp hq x y caps (inc.trans sub) h r hr
  have key := row_comparison hit F ha ht hj hd lo hi hf pos loss base
  rw [Joint.restricted_eq] at key
  exact key

end PolylogExtractors.Mosaic

end

/-! ## Moments of the exceptional cost of a binomial row -/

section

open Classical

namespace PolylogExtractors.Mosaic

private theorem choose_tilt {J : ℕ} (hJ : 1 ≤ J) (i t : ℕ) :
    (i.choose t : ℝ) ^ J * 4 ^ t ≤ (4 * 2 ^ J : ℝ) ^ i := by
  rcases lt_or_ge i t with hi | hi
  · rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hJ),
      zero_mul]
    positivity
  have hc : (i.choose t : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i t
  rw [mul_pow, pow_right_comm (2 : ℝ), mul_comm ((i.choose t : ℝ) ^ J)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hi) (pow_le_pow_left₀ (by positivity) hc J)
    (by positivity) (by positivity)

private theorem row_exp_bound {t : ℕ} (ht : 0 < t) :
    Real.exp t * 2 ^ (t / 2) < 4 ^ t := by
  have he : Real.exp 1 ^ 2 < 8 := by
    apply (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2).trans_lt
    norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [← mul_one (t : ℝ), Real.exp_natCast_mul, mul_pow, pow_right_comm (Real.exp 1),
    ← pow_mul (2 : ℝ), pow_right_comm (4 : ℝ)]
  calc
    _ < (8 : ℝ) ^ t * 2 ^ t :=
      mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (pow_lt_pow_left₀ he (by positivity) ht.ne')
        (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self t 2)) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, show (8 : ℝ) * 2 = 4 ^ 2 by norm_num]

private theorem row_tilt (R t : ℕ) {J : ℕ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.range (R + 1), (Nat.choose R i : ℝ) * μ ^ i * (1 - μ) ^ (R - i) *
      (Nat.choose i t : ℝ) ^ J) * 4 ^ t ≤ Real.exp (4 * 2 ^ J * (R * μ)) := by
  have hq : 0 ≤ 1 - μ := sub_nonneg.mpr hu
  rw [Finset.sum_mul]
  calc
    _ ≤ (4 * 2 ^ J * μ + (1 - μ)) ^ R := by
      rw [add_pow]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc _ ((i.choose t : ℝ) ^ J) (4 ^ t)]
      refine (mul_le_mul_of_nonneg_left (choose_tilt hJ i t) (by positivity)).trans_eq ?_
      rw [mul_pow (4 * 2 ^ J : ℝ) μ]
      ac_rfl
    _ ≤ Real.exp (4 * 2 ^ J * μ) ^ R := by
      apply pow_le_pow_left₀ (by positivity)
      exact (add_le_add le_rfl (sub_le_self _ hμ)).trans (Real.add_one_le_exp _)
    _ = Real.exp (4 * 2 ^ J * (R * μ)) := by
      rw [← Real.exp_natCast_mul, mul_left_comm (R : ℝ)]

/-- For a binomial row with mean at most `a`, tilt each hit by an extra factor of four.
This gives the threshold `4 * 2 ^ J * a` for the moment of order `J`. -/
theorem row_tail {R a t J : ℕ} (μ : ℝ) (ha : 1 ≤ a) (hR : R = 2 ^ a)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hl : (R : ℝ) * μ ≤ a)
    (ht : 4 * 2 ^ J * a ≤ t) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.range (R + 1), (Nat.choose R i : ℝ) * μ ^ i * (1 - μ) ^ (R - i) *
      (Nat.choose i t : ℝ) ^ J) ≤ 1 / (2 : ℝ) ^ (t / 2) := by
  subst hR
  have ht₀ : 0 < t := lt_of_lt_of_le (Nat.mul_pos (by positivity) ha) ht
  have ht' : (4 : ℝ) * 2 ^ J * a ≤ t := by exact_mod_cast ht
  apply le_of_mul_le_mul_right _ (show 0 < (4 : ℝ) ^ t by positivity)
  rw [div_mul_eq_mul_div, one_mul]
  refine (row_tilt (2 ^ a) t hμ hu hJ).trans ?_
  calc
    _ ≤ Real.exp t :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ht')
    _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (row_exp_bound ht₀).le

end PolylogExtractors.Mosaic

end

/-! ## Moments of the normalized row polynomial under the binomial law -/

section

namespace PolylogExtractors.Mosaic

open Finset

/-- On a nonempty row the odd truncation can only increase the normalized value. -/
theorem ideal_lower {t i : ℕ} {π : ℝ} (ht : Odd t) (hp : π ≤ 1) (hi : 0 < i) :
    π / (1 - π) ≤ (π - cut t i) / (1 - π) := by
  rw [cut_spec ht hi, sub_neg_eq_add]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (sub_nonneg.mpr hp)

private def exactRow (π : ℝ) (i : ℕ) : ℝ :=
  (π - if i = 0 then 1 else 0) / (1 - π)

/-- The empty row has mass `π`. All other counts give the same normalized value. -/
private theorem exact_moments {R : ℕ} {π : ℝ} (p : ℕ → ℝ) (hd : 0 < 1 - π)
    (h0 : p 0 = π) (hm : ∑ i ∈ range (R + 1), p i = 1) :
    (∑ i ∈ range (R + 1), p i * exactRow π i) = 0 ∧
    (∑ i ∈ range (R + 1), p i * (exactRow π i) ^ 2) = π / (1 - π) := by
  rw [sum_range_succ', h0] at hm
  have rest := eq_sub_of_add_eq hm
  have empty : exactRow π 0 = -1 := by
    rw [exactRow, ite_eq_left rfl, ← neg_sub, neg_div, div_self hd.ne']
  have hit (i : ℕ) : exactRow π (i + 1) = π / (1 - π) := by simp [exactRow]
  constructor <;> rw [sum_range_succ'] <;> simp only [hit, ← sum_mul, rest, h0, empty]
  · rw [mul_div_cancel₀ _ hd.ne', mul_neg_one, add_neg_cancel]
  · field_simp
    ring

/-- The normalized error lies between zero and twice the omitted binomial bound.
In the square, the cross term costs at most twice this error. -/
private theorem compare_cut {t : ℕ} {π : ℝ} (ht : Odd t) (hp : π ≤ 1 / 2) (i : ℕ) :
    let z := (π - cut t i) / (1 - π)
    let c := (Nat.choose i t : ℝ)
    exactRow π i ≤ z ∧ z ≤ exactRow π i + 2 * c ∧
      z ^ 2 ≤ (exactRow π i) ^ 2 + 4 * c + 4 * c ^ 2 := by
  intro z c
  have hd : 0 < 1 - π := by linarith only [hp]
  have hw : exactRow π i ≤ 1 := by
    apply (div_le_one hd).mpr
    split <;> linarith only [hp]
  have lo : exactRow π i ≤ z := by
    by_cases hi : i = 0
    · simp [exactRow, z, hi, cut_zero]
    rw [exactRow, ite_eq_right hi, sub_zero]
    exact ideal_lower ht (by linarith only [hp]) (Nat.pos_of_ne_zero hi)
  have err : z - exactRow π i ≤ 2 * c := by
    unfold z exactRow
    rw [← sub_div, sub_sub_sub_cancel_left, div_le_iff₀ hd]
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    refine (cut_error ht).trans ?_
    change c ≤ 2 * c * (1 - π)
    have hc : 0 ≤ c := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hp hc]
  refine ⟨lo, by linarith only [err], ?_⟩
  have he := sub_nonneg.mpr lo
  linarith only [pow_le_pow_left₀ he err 2, mul_le_mul_of_nonneg_right hw he, err]

/-- The first two moments differ from the empty-row model by at most the stated
allowance in the directions needed for the row estimate. -/
theorem ideal {R a t : ℕ} (μ : ℝ) (ha : 1 ≤ a) (hR : R = 2 ^ a)
    (hμ : 0 ≤ μ) (hu : μ ≤ 1) (hl : (R : ℝ) * μ ≤ a)
    (ht : 128 * a ≤ t) (ht' : Odd t) (hp : (1 - μ) ^ R ≤ 1 / 2) :
    let π := (1 - μ) ^ R
    let z := fun i => (π - cut t i) / (1 - π)
    let p := fun i => (Nat.choose R i : ℝ) * μ ^ i * (1 - μ) ^ (R - i)
    |∑ i ∈ range (R + 1), p i * z i| ≤ 16 / (2 : ℝ) ^ (t / 2) ∧
    (∑ i ∈ range (R + 1), p i * (z i) ^ 2) ≤ π / (1 - π) + 16 / (2 : ℝ) ^ (t / 2) := by
  intro π z p
  change π ≤ 1 / 2 at hp
  have hn (i : ℕ) : 0 ≤ p i := by
    have h := sub_nonneg.mpr hu
    unfold p
    positivity
  have hm : ∑ i ∈ range (R + 1), p i = 1 := by
    have h := add_pow μ (1 - μ) R
    rw [show μ + (1 - μ) = 1 by ring, one_pow] at h
    rw [h]
    refine sum_congr rfl fun i _ => ?_
    unfold p
    ac_rfl
  have h0 : p 0 = π := by simp [p, π]
  obtain ⟨m₁, m₂⟩ := exact_moments p (by linarith only [hp]) h0 hm
  let c := fun i => (Nat.choose i t : ℝ)
  have e₁ : (∑ i ∈ range (R + 1), p i * c i) ≤ 1 / (2 : ℝ) ^ (t / 2) := by
    simpa only [pow_one] using row_tail (J := 1) μ ha hR hμ hu hl
      (le_trans (Nat.mul_le_mul_right a (by decide)) ht) le_rfl
  have e₂ : (∑ i ∈ range (R + 1), p i * c i ^ 2) ≤ 1 / (2 : ℝ) ^ (t / 2) :=
    row_tail (J := 2) μ ha hR hμ hu hl (le_trans (Nat.mul_le_mul_right a (by decide)) ht)
      (by decide)
  have he : 0 ≤ 1 / (2 : ℝ) ^ (t / 2) := by positivity
  rw [show (16 : ℝ) / 2 ^ (t / 2) = 16 * (1 / 2 ^ (t / 2)) by ring]
  constructor
  · have nonneg : 0 ≤ ∑ i ∈ range (R + 1), p i * z i :=
      m₁.symm.le.trans (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (compare_cut ht' hp i).1 (hn i))
    rw [abs_of_nonneg nonneg]
    calc
      _ ≤ (∑ i ∈ range (R + 1), p i * exactRow π i) +
          2 * ∑ i ∈ range (R + 1), p i * c i := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm 2, ← mul_add]
        exact mul_le_mul_of_nonneg_left (compare_cut ht' hp i).2.1 (hn i)
      _ ≤ _ := by linarith only [m₁, e₁, he]
  · calc
      _ ≤ (∑ i ∈ range (R + 1), p i * (exactRow π i) ^ 2) +
          4 * (∑ i ∈ range (R + 1), p i * c i) +
          4 * (∑ i ∈ range (R + 1), p i * c i ^ 2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm 4, mul_left_comm 4, ← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (compare_cut ht' hp i).2.2 (hn i)
      _ ≤ _ := by linarith only [m₂, e₁, e₂, he]

end PolylogExtractors.Mosaic

end

/-! ## The binomial law for the number of hits in a uniform word -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]

/-- For a prescribed hit set, each position restricts its letter independently. -/
private theorem hit_set_mass (b : I → W → Prop) [∀ i, DecidablePred (b i)]
    (m : ℕ) (hm : ∀ i, (univ.filter (b i)).card = m) (A : Finset I) :
    let μ := (m : ℝ) / Fintype.card W
    ((univ.filter fun w : I → W => (univ.filter fun i => b i (w i)) = A).card : ℝ) /
      (Fintype.card W : ℝ) ^ Fintype.card I =
      μ ^ A.card * (1 - μ) ^ (Fintype.card I - A.card) := by
  intro μ
  let T (i : I) := univ.filter fun x => b i x ↔ i ∈ A
  have fiber : (univ.filter fun w : I → W => (univ.filter fun i => b i (w i)) = A) =
      Fintype.piFinset T := by
    ext w
    simp only [T, Fintype.mem_piFinset, Finset.ext_iff, mem_filter, mem_univ, true_and]
  calc
    _ = ∏ i, ((T i).card : ℝ) / Fintype.card W := by
      rw [fiber, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib, prod_const, card_univ]
    _ = _ := by
      rw [← prod_mul_prod_compl A, ← card_compl A]
      refine congrArg₂ (· * ·) (prod_eq_pow_card ?_) (prod_eq_pow_card ?_)
      · intro i hi
        have h : T i = univ.filter (b i) := by ext x; simp [T, hi]
        rw [h, hm i]
      · intro i hi
        have h : T i = (univ.filter (b i))ᶜ := by ext x; simp [T, mem_compl.mp hi]
        rw [h, card_compl, Nat.cast_sub (card_le_univ _), hm i,
          same_sub_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The tests can depend on the position as long as each accepts exactly `m` letters. -/
theorem count_law (b : I → W → Prop) [∀ i, DecidablePred (b i)]
    (m : ℕ) (hm : ∀ i, (univ.filter (b i)).card = m) (f : ℕ → ℝ) :
    let μ := (m : ℝ) / Fintype.card W
    let R := Fintype.card I
    (∑ w : I → W, f (univ.filter fun i => b i (w i)).card) / (Fintype.card W : ℝ) ^ R =
      ∑ i ∈ range (R + 1), (Nat.choose R i : ℝ) * μ ^ i * (1 - μ) ^ (R - i) * f i := by
  intro μ R
  let hits (w : I → W) := univ.filter fun i => b i (w i)
  let g (i : ℕ) := μ ^ i * (1 - μ) ^ (R - i) * f i
  calc
    _ = ∑ A : Finset I, g A.card := by
      rw [← sum_fiberwise' univ hits (fun A => f A.card), sum_div]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_const, nsmul_eq_mul, ← div_mul_eq_mul_div]
      exact congrArg (· * f A.card) (hit_set_mass b m hm A)
    _ = _ := by
      rw [← powerset_univ, sum_powerset, card_univ]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_powersetCard i univ g, card_univ, nsmul_eq_mul]
      simp only [g, R, mul_assoc]

end PolylogExtractors.Mosaic

end
