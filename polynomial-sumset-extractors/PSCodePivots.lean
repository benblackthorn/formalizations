module

public import PSCodeData
import PSEvalProofs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.GeomSum

/-! Pivots of projected moments and their one-element deletions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a m : ℕ}

private def binaryWeight (S : Finset (Fin m)) : ℕ := ∑ i ∈ S, 2 ^ i.val

private theorem weight_lt_of_last_bit {R S : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ S \ R) (hmax : ∀ j ∈ R \ S, j ≤ i) :
    binaryWeight R < binaryWeight S := by
  apply Finset.sum_sdiff_lt_sum_sdiff.mp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have hlt : ∀ k ∈ (R \ S).image Fin.val, k < i.val := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Fin.lt_def.mp ((hmax j hj).lt_of_ne
      (ne_of_mem_of_not_mem (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hi).2))
  simpa only [Finset.sum_image Fin.val_injective.injOn] using Nat.geomSum_lt (m := 2) le_rfl hlt

private theorem binaryWeight_injective : Function.Injective (binaryWeight (m := m)) := by
  intro R S heq
  by_contra hne
  have hdiff : (R \ S ∪ S \ R).Nonempty := Finset.symmDiff_nonempty.mpr hne
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id hdiff
  rcases Finset.mem_union.mp hi with h | h
  · exact heq.symm.not_lt (weight_lt_of_last_bit h fun j hj =>
      hmax j (Finset.mem_union_right _ hj))
  · exact heq.not_lt (weight_lt_of_last_bit h fun j hj => hmax j (Finset.mem_union_left _ hj))

private theorem weight_insert_lt {R S : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ S) (hlt : binaryWeight R < binaryWeight (S.erase i)) :
    binaryWeight (insert i R) < binaryWeight S := by
  unfold binaryWeight at *
  rw [← Finset.add_sum_erase S _ hi]
  by_cases h : i ∈ R
  · rw [Finset.insert_eq_of_mem h]
    exact hlt.trans_le (Nat.le_add_left _ _)
  · rw [Finset.sum_insert h]
    exact Nat.add_lt_add_left hlt _

variable {E : Type} [AddCommGroup E] [Module F E]

private def IsPivot (v : Finset (Fin m) → E) (S : Finset (Fin m)) : Prop :=
  v S ∉ Submodule.span F (v '' {R | binaryWeight R < binaryWeight S})

/-- Each pivot contributes one dimension, even if only some pivots are retained. -/
private theorem pivot_card (v : Finset (Fin m) → E) (B : Finset (Finset (Fin m)))
    (hB : ∀ S ∈ B, IsPivot v S) :
    B.card = spanDim (v '' (B : Set (Finset (Fin m)))) := by
  have hind : LinearIndepOn F v (B : Set (Finset (Fin m))) := by
    induction B using Finset.induction_on_max_value binaryWeight with
    | empty =>
      rw [Finset.coe_empty]
      exact linearIndepOn_empty _ _
    | insert S B hs hmax ih =>
      rw [Finset.coe_insert]
      refine (ih fun R hr => hB R (Finset.mem_insert_of_mem hr)).insert ?_
      intro hmem
      apply hB S (Finset.mem_insert_self _ _)
      refine Submodule.span_mono (Set.image_mono ?_) hmem
      intro R hr
      exact (hmax R hr).lt_of_ne (binaryWeight_injective.ne (ne_of_mem_of_not_mem hr hs))
  rw [spanDim, Set.image_eq_range, finrank_span_eq_card hind.linearIndependent]
  exact (Fintype.card_coe B).symm

private theorem pivots_span (v : Finset (Fin m) → E) (B : Finset (Finset (Fin m)))
    (hB : ∀ S, IsPivot v S → S ∈ B) :
    Submodule.span F (v '' (B : Set (Finset (Fin m)))) = Submodule.span F (Set.range v) := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨S, rfl⟩
  induction S using (measure binaryWeight).wf.induction with
  | h S ih =>
    by_cases hp : IsPivot v S
    · exact Submodule.subset_span ⟨S, hB S hp, rfl⟩
    · unfold IsPivot at hp
      refine (Submodule.span_le.mpr ?_ : Submodule.span F
        (v '' {R | binaryWeight R < binaryWeight S}) ≤ _) (not_not.mp hp)
      rintro _ ⟨R, hr, rfl⟩
      exact ih R hr

private theorem point_indicator (z : V m) :
    ∃ f : Coeff m m, eval f z = 1 ∧ ∀ y, y ≠ z → eval f y = 0 := by
  let L (i : Fin m) : V m →ᵃ[F] F := AffineMap.const F (V m) (1 - z i) + AffineMap.proj i
  obtain ⟨f, hf⟩ := exists_eval_prod_affine (D := m) Finset.univ L (by simp)
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    exact Finset.prod_eq_one fun i _ => sub_add_cancel 1 (z i)
  · intro y hy
    rw [hf]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have binary : ∀ b c : F, b ≠ c → 1 - c + b = 0 := by decide
    exact Finset.prod_eq_zero (Finset.mem_univ i) (binary _ _ hi)

/-- Indicators of the projected points recover every vector in the set from its moments. -/
private theorem moments_span (T : Finset (V a)) (P : V a →ₗ[F] V m)
    (hinj : Set.InjOn P (T : Set (V a))) :
    Submodule.span F (Set.range (codeMoment a m P T)) = Submodule.span F (T : Set (V a)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S, rfl⟩
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨f, hone, hzero⟩ := point_indicator (P x)
    have hsum : (∑ S : Term m m, f S • codeMoment a m P T S.val) = x := by
      simp only [codeMoment, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      change (∑ y ∈ T, eval f (P y) • y) = x
      rw [Finset.sum_eq_single_of_mem x hx, hone, one_smul]
      intro y hy hne
      rw [hzero _ (fun h => hne (hinj hy hx h)), zero_smul]
    rw [← hsum]
    exact Submodule.sum_mem _ fun S _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- Multiplying each input coordinate by a fixed projected bit gives a quadratic function. -/
private theorem coordinate_contraction (P : V a →ₗ[F] V m) (i : Fin m) :
    ∃ D : Coeff a 2 →ₗ[F] V a, ∀ x, D (values 2 x) = P x i • x := by
  have hcoord (j : Fin a) : ∃ f : Coeff a 2, ∀ x, eval f x = P x i * x j := by
    let L : Bool → V a →ᵃ[F] F
      | true => ((LinearMap.proj i).comp P).toAffineMap
      | false => AffineMap.proj j
    obtain ⟨f, hf⟩ := exists_eval_prod_affine (D := 2) Finset.univ L (by simp)
    refine ⟨f, fun x => ?_⟩
    rw [hf, Fintype.prod_bool]
    rfl
  choose f hf using hcoord
  refine ⟨LinearMap.pi fun j => ∑ t, f j t • (LinearMap.proj t : Coeff a 2 →ₗ[F] F), ?_⟩
  intro x
  funext j
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  exact hf j x

private def quadraticMoment (P : V a →ₗ[F] V m) (T : Finset (V a))
    (R : Finset (Fin m)) : Coeff a 2 :=
  ∑ x ∈ T, mon (P x) R • values 2 x

private theorem contract_moments (P : V a →ₗ[F] V m) (T : Finset (V a)) (i : Fin m) :
    ∃ D : Coeff a 2 →ₗ[F] V a, ∀ R,
      D (quadraticMoment P T R) = codeMoment a m P T (insert i R) := by
  obtain ⟨D, hD⟩ := coordinate_contraction P i
  refine ⟨D, fun R => ?_⟩
  simp only [quadraticMoment, codeMoment, map_sum, map_smul, hD, smul_smul, mon]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i ∈ R
  · have binary : ∀ b : F, b * b = b := by decide
    rw [Finset.insert_eq_of_mem hi, ← Finset.prod_erase_mul R (P x) hi, mul_assoc, binary]
  · rw [Finset.prod_insert hi, mul_comm]

/-- Deleting a bit from a pivot gives a quadratic pivot. Contraction restores that bit
and sends all earlier moments to earlier moments. -/
private theorem erase_pivot (P : V a →ₗ[F] V m) (T : Finset (V a))
    {S : Finset (Fin m)} (hp : IsPivot (codeMoment a m P T) S) {i : Fin m} (hi : i ∈ S) :
    IsPivot (quadraticMoment P T) (S.erase i) := by
  obtain ⟨D, hD⟩ := contract_moments P T i
  intro hmem
  have himage := Submodule.apply_mem_span_image_of_mem_span D hmem
  rw [hD, Finset.insert_erase hi] at himage
  apply hp
  refine Submodule.span_mono ?_ himage
  rintro _ ⟨_, ⟨R, hlt, rfl⟩, rfl⟩
  exact ⟨insert i R, weight_insert_lt hi hlt, (hD R).symm⟩

/-- To bound the number of deletions, take the pivot moments as a basis of the span of T.
The pivot indices have size greater than s and their deletions index independent
quadratic moments. -/
theorem code_pivots : CodePivots := by
  intro a m s T P hinj hzero
  let B := Finset.univ.filter (IsPivot (codeMoment a m P T))
  have hB (S : Finset (Fin m)) : S ∈ B ↔ IsPivot (codeMoment a m P T) S := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [pivot_card _ B (fun S => (hB S).mp), spanDim, pivots_span _ B (fun S => (hB S).mpr),
      moments_span T P hinj]
    rfl
  · intro S hs
    apply Nat.lt_of_not_ge
    intro hsize
    apply (hB S).mp hs
    rw [show codeMoment a m P T S = 0 from hzero ⟨S, hsize⟩]
    exact Submodule.zero_mem _
  · have hfaces : ∀ R ∈ codeFaces m B, IsPivot (quadraticMoment P T) R := by
      intro R hr
      obtain ⟨S, hs, hmem⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact erase_pivot P T ((hB S).mp hs) hi
    rw [pivot_card _ _ hfaces]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨R, _, rfl⟩
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

end PolynomialSums
