module

public import PSWeakData
import PSRare

/-! Shared affine samples with independent evaluations in each retained row. -/

public section
noncomputable section
open Classical
open Finset
namespace PolynomialSums

variable {a t h l u d b : ℕ}

/-- Applying the rank bound to the whole cube in dimension `t / 2` also bounds `2 * b`. -/
private theorem sampling_scale (hd : 2 ≤ d) (hrank : EvaluationRank d) :
    ∃ C : ℕ, 0 < C ∧ ∀ t u b : ℕ, 1 ≤ u → 2 ^ (2 * b) ≤ u → C * u ≤ t ^ d →
      ∀ W : Submodule F (Coeff t d), Module.finrank F W ≤ u →
        (univ.filter fun y : V t => values d y ∈ W).card * 2 ^ (b + 1) ≤ 2 ^ t := by
  obtain ⟨K, hK, rank⟩ := hrank
  refine ⟨3 ^ d * (K + d), Nat.mul_pos (Nat.pow_pos (by decide)) (by omega), ?_⟩
  intro t u b hu hb hscale
  have hlt : 3 ^ d * (K * u) < t ^ d := by
    rw [← Nat.mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))) hu) hscale
  have ht : 3 < t := by
    by_contra! ht
    exact hlt.not_ge ((Nat.pow_le_pow_left ht _).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos hK hu)))
  let m := t / 2
  have hm : 1 ≤ m := by omega
  have slack : K * u < m ^ d := by
    have h := hlt.trans_le (Nat.pow_le_pow_left (show t ≤ 3 * m by omega) d)
    rw [Nat.mul_pow] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have full := rank m m hm univ (cube_size m).ge
  rw [coe_univ, Set.image_univ] at full
  have size : Fintype.card (V m) = 2 ^ m := card_univ.symm.trans (cube_size m)
  have small : u < 2 ^ m := by
    have dim := finrank_range_le_card (R := F) (values (a := m) d)
    rw [size] at dim
    exact Nat.lt_of_mul_lt_mul_left (slack.trans_le (full.trans (Nat.mul_le_mul_left K dim)))
  have gap : 2 * b < m := by
    by_contra! hle
    exact small.not_ge ((Nat.pow_le_pow_right Nat.two_pos hle).trans hb)
  intro W hW
  let S := univ.filter fun y : V t => values d y ∈ W
  have few : S.card < 2 ^ m := by
    by_contra! hmany
    have dim : spanDim (values d '' (S : Set (V t))) ≤ Module.finrank F W := by
      apply Submodule.finrank_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      exact (mem_filter.mp hy).2
    exact slack.not_ge ((rank t m hm S hmany).trans (Nat.mul_le_mul_left _ (dim.trans hW)))
  refine (Nat.mul_le_mul_right _ few.le).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem rare_discard {g : V h → V a →ᵃ[F] V t} (hg : UniformRows g)
    (x : V a) (W : Submodule F (Coeff t d))
    (few : (univ.filter fun y : V t => values d y ∈ W).card * 2 ^ (b + 1) ≤ 2 ^ t) :
    Rare (fun z => values d (g z x) ∈ W) (b + 1) := by
  let S := univ.filter fun y : V t => values d y ∈ W
  refine rare_cover (k := t) (fun (y : ↥S) z => g z x = y.val) ?_ ?_ ?_
  · exact fun z hz => ⟨⟨g z x, mem_filter.mpr ⟨mem_univ _, hz⟩⟩, rfl⟩
  · intro y
    unfold Rare
    rw [hg x y.val, ← card_univ, cube_size]
  · rw [Fintype.card_coe]
    exact few

private theorem orient_row (φ : V h → F) :
    ∃ c : F, uniformMean (fun z => bitSign (c + φ z)) =
      |uniformMean fun z => bitSign (φ z)| := by
  rcases le_total 0 (uniformMean fun z => bitSign (φ z)) with hpos | hneg
  · exact ⟨0, by simp only [zero_add, abs_of_nonneg hpos]⟩
  · have flip (x : F) : bitSign (1 + x) = -bitSign x := by
      rcases (show ∀ y : F, y = 0 ∨ y = 1 by decide) x with rfl | rfl <;>
        simp [bitSign, show (1 : F) + 1 = 0 by decide]
    refine ⟨1, ?_⟩
    rw [abs_of_nonpos hneg]
    simp only [uniformMean, flip, sum_neg_distrib, neg_div]

private theorem retained_mean (φ : V h → F) (P : V h → Prop) [DecidablePred P]
    (hp : Rare P (b + 1)) (hφ : 1 / (2 : ℝ) ^ b < uniformMean fun z => bitSign (φ z)) :
    1 / (2 : ℝ) ^ (b + 1) < uniformMean fun z => if ¬ P z then bitSign (φ z) else 0 := by
  have hcard : 0 < (Fintype.card (V h) : ℝ) := by exact_mod_cast Fintype.card_pos
  have loss : uniformMean (fun z => if P z then 1 else 0) ≤ 1 / (2 : ℝ) ^ (b + 1) := by
    rw [uniformMean, sum_boole, div_le_div_iff₀ hcard (pow_pos zero_lt_two _), one_mul]
    rw [Rare, Nat.card_eq_fintype_card, Fintype.card_subtype] at hp
    exact_mod_cast hp
  apply lt_of_add_lt_add_right (a := 1 / (2 : ℝ) ^ (b + 1))
  conv_lhs => rw [pow_succ, div_mul_eq_div_div, add_halves]
  refine hφ.trans_le (le_trans ?_ (add_le_add le_rfl loss))
  unfold uniformMean
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hcard.le
  refine sum_le_sum fun z _ => ?_
  by_cases hz : P z
  · simp only [hz, not_true_eq_false, ite_false, ite_true, zero_add]
    unfold bitSign
    split
    · exact le_rfl
    · exact neg_le_self zero_le_one
  · simp [hz]

private theorem shared_index (hl : 1 ≤ l) (w : Fin l → V h → ℝ) (r : ℝ)
    (hw : ∀ i, r < uniformMean (w i)) : ∃ z, (l : ℝ) * r < ∑ i, w i z := by
  have rows : (univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, mem_univ _⟩
  have hcard : 0 < (Fintype.card (V h) : ℝ) := by exact_mod_cast Fintype.card_pos
  have total := sum_lt_sum_of_nonempty rows (fun i _ => (lt_div_iff₀ hcard).mp (hw i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at total
  have avg : (∑ _ : V h, (l : ℝ) * r) < ∑ z, ∑ i, w i z := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, sum_comm]
    exact total
  obtain ⟨z, _, hz⟩ := exists_lt_of_sum_lt avg
  exact ⟨z, hz⟩

/-- Choose each column from its strict prefix. Its contribution is then fixed. -/
private theorem choose_columns (hu : 1 ≤ u) (Y : Fin l → V h → V t)
    (w : Fin l → V h → ℝ) (r : ℝ)
    (step : ∀ W : Fin l → Submodule F (Coeff t d), (∀ i, Module.finrank F (W i) ≤ u) →
      ∃ z, r < ∑ i, if values d (Y i z) ∉ W i then w i z else 0) :
    ∃ s : Fin u → V h, (u : ℝ) * r < ∑ i, ∑ j ∈ weakKept d (Y i ∘ s), w i (s j) := by
  let prior (j : Fin u) (p : ∀ k : Fin u, k < j → V h) (i : Fin l) :=
    Submodule.span F (Set.range fun k : Set.Iio j => values d (Y i (p k.val k.property)))
  have dim (j : Fin u) (p : ∀ k : Fin u, k < j → V h) (i : Fin l) :
      Module.finrank F (prior j p i) ≤ u := by
    refine (finrank_range_le_card (R := F) _).trans ?_
    exact (Fintype.card_subtype_le _).trans (Fintype.card_fin u).le
  let next (j : Fin u) (p : ∀ k : Fin u, k < j → V h) := choose (step _ (dim j p))
  let s := wellFounded_lt.fix (C := fun _ : Fin u => V h) next
  have gain (j : Fin u) : r < ∑ i, if values d (Y i (s j)) ∉
      Submodule.span F ((values d ∘ (Y i ∘ s)) '' Set.Iio j) then w i (s j) else 0 := by
    let p (k : Fin u) (_ : k < j) := s k
    have hs : s j = next j p := wellFounded_lt.fix_eq next j
    simp only [hs, Set.image_eq_range]
    exact choose_spec (step _ (dim j p))
  refine ⟨s, ?_⟩
  have columns : (univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu⟩, mem_univ _⟩
  have bound := sum_lt_sum_of_nonempty columns (fun j _ => gain j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at bound
  simpa only [weakKept, sum_filter, Function.comp_apply] using bound

/-- A single list of affine sections retains more than half the prescribed bias
after removing dependent evaluations separately in each row. -/
theorem weak_sampling : ∀ d : ℕ, 2 ≤ d → EvaluationRank d → WeakSampling d := by
  intro d hd hrank
  obtain ⟨C, hC, scale⟩ := sampling_scale hd hrank
  refine ⟨C, hC, ?_⟩
  intro n a t h l u b hl hu hb hscale f T X g σ hg hscore
  let Y (i : Fin l) (z : V h) := g z (X i)
  let φ (i : Fin l) (z : V h) := σ z + f (T (X i, Y i z))
  choose α hα using fun i => orient_row (φ i)
  let w (i : Fin l) (z : V h) := bitSign (α i + φ i z)
  have mean (i : Fin l) : 1 / (2 : ℝ) ^ b < uniformMean (w i) :=
    (hscore i).trans_eq (hα i).symm
  let r := 1 / (2 : ℝ) ^ (b + 1)
  have step (W : Fin l → Submodule F (Coeff t d)) (hW : ∀ i, Module.finrank F (W i) ≤ u) :
      ∃ z, (l : ℝ) * r < ∑ i, if values d (Y i z) ∉ W i then w i z else 0 := by
    apply shared_index hl (fun i z => if values d (Y i z) ∉ W i then w i z else 0) r
    intro i
    have few := scale t u b hu hb hscale (W i) (hW i)
    exact retained_mean (fun z => α i + φ i z) _ (rare_discard hg (X i) (W i) few) (mean i)
  obtain ⟨s, hs⟩ := choose_columns hu Y w ((l : ℝ) * r) step
  refine ⟨s, α, ?_⟩
  unfold WeakLarge
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [Nat.cast_mul, mul_comm (l : ℝ)]
  simpa only [r, w, φ, Y, Function.comp_apply, add_assoc, ← mul_div_assoc, mul_one] using! hs

end PolynomialSums
