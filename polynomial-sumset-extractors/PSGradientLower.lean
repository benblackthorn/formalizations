module

public import PSFlatData
import PSFlatGeometry
import Mathlib.Algebra.Field.ZMod

/-! Lower bounds for zero gradients and sections of the gradient graph on coordinate flats. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n D k r : ℕ}

private theorem grad_zero_on_initialFlat {f : Coeff n D} (hf : ZeroOnFlat k r f)
    {x : V n} (hx : x ∈ initialFlat n k) (i : Fin n) (hi : i.val < r) :
    grad f x i = 0 := by
  have hzero : (0 : V n) ∈ extendedFlat n k r :=
    Finset.mem_union_left _ (by simp [initialFlat])
  have heval : eval f x = 0 := by simpa only [add_zero] using hf x hx 0 hzero
  have hstep := single_mem_extendedFlat k i hi
  simp only [grad, hf x hx _ hstep, heval, add_zero]

private theorem count_on_initialFlat (hg : FlatGeometry) (hkn : k ≤ n) {P : V n → Prop}
    (h : ∀ x ∈ initialFlat n k, P x) : 2 ^ k ≤ Nat.card {x // P x} := by
  calc
    2 ^ k = Nat.card (initialFlat n k) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, (hg n k k le_rfl hkn).1]
    _ ≤ _ := Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ h).injective

/-- For every 1 ≤ k ≤ a, the gradient vanishes at 2^k or more inputs with probability
at least 2^(-C a k^d). It suffices that the polynomial vanish on the first k-space
and its translates by coordinate vectors. -/
theorem gradient_lower_of_flat (hg : FlatGeometry) (hz : ZeroOnFlatBound) : GradientLower := by
  intro d hd
  obtain ⟨C, hC, bound⟩ := hz d hd
  refine ⟨C, hC, ?_⟩
  intro a k hk hka
  refine (bound a k a hk hka le_rfl).trans (Nat.mul_le_mul_right _ ?_)
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro f hf
  apply count_on_initialFlat hg hka
  intro x hx
  exact funext fun i => grad_zero_on_initialFlat hf hx i i.isLt

private theorem projectedSection_of_zeroOnFlat (hg : FlatGeometry) (hkr : k ≤ r) (hrn : r ≤ n)
    {f : Coeff n D} (hf : ZeroOnFlat k r f) : ProjectedSection k r f := by
  let s := {i : Fin n | i.val < r}
  refine ⟨(Pi.spanSubset F s).prod (Pi.spanSubset F sᶜ), 0, ?_, ?_, ?_⟩
  · rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, Pi.dim_spanSubset,
      Pi.dim_spanSubset, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.prod_map_fst,
      Pi.dim_spanSubset, ← Set.fintypeCard_eq_ncard]
    change r ≤ Fintype.card {i : Fin n // i.val < r}
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hrn]
  · apply count_on_initialFlat hg (hkr.trans hrn)
    intro x hx
    rw [sub_zero, Submodule.mem_prod, Pi.mem_spanSubset_iff, Pi.mem_spanSubset_iff]
    constructor
    · intro i hi
      exact (Finset.mem_filter.mp hx).2 i (hkr.trans (le_of_not_gt hi))
    · intro i hi
      exact grad_zero_on_initialFlat hf hx i (not_not.mp hi)

/-- The first r input coordinates and the complementary output coordinates give an n-flat
that contains at least 2^k points of the gradient graph with probability at least 2^(-C r k^d). -/
theorem projected_lower_of_flat (hg : FlatGeometry) (hz : ZeroOnFlatBound) : ProjectedLower := by
  intro d hd
  obtain ⟨C, hC, bound⟩ := hz d hd
  refine ⟨C, hC, ?_⟩
  intro n k r hk hkr hrn
  refine (bound n k r hk hkr hrn).trans (Nat.mul_le_mul_right _ ?_)
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  exact fun _ hf => projectedSection_of_zeroOnFlat hg hkr hrn hf

end PolynomialSums
