module

public import PSGridSampleData
import PSEvalProofs
import Mathlib.Algebra.Field.ZMod

/-! Interpolation on sums with one-hot group labels. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n i j m : ℕ}

private theorem one_hot_product (u w : Fin i → Fin m) :
    (∏ k, gridOneHot w k (u k)) = if u = w then 1 else 0 := by
  by_cases h : u = w
  · subst w
    simp [gridOneHot]
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Pi.single_eq_of_ne hk 1)

private theorem coordinate_form {ι : Type} [DecidableEq ι] {Z : ι → V n}
    (hZ : LinearIndependent F Z) (a : ι) :
    ∃ L : V n →ₗ[F] F, ∀ b, L (Z b) = if a = b then 1 else 0 := by
  let B := Module.Basis.span hZ
  obtain ⟨L, hL⟩ := (B.coord a).exists_extend
  refine ⟨L, fun b => ?_⟩
  have h := LinearMap.congr_fun hL (B b)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, B.coord_apply, B.repr_self,
    Finsupp.single_apply] at h
  simpa only [B, Module.Basis.coe_span_apply] using h

private theorem eval_cell_product (A : V n →ᵃ[F] GridLabel i j m)
    (u : Fin i → Fin m) (v : Fin j → Fin m) (L R : V n →ₗ[F] F) :
    ∃ f : Coeff n (i + j + 2), ∀ x, eval f x =
      ((∏ k, (A x).1 k (u k)) * ∏ l, (A x).2 l (v l)) * (L x * R x) := by
  let block {a : ℕ} (w : Fin a → Fin m) (Q : V n →ᵃ[F] (Fin a → V m)) (k : Fin a) :=
    (AffineMap.proj (w k) : V m →ᵃ[F] F).comp
      ((AffineMap.proj k : (Fin a → V m) →ᵃ[F] V m).comp Q)
  let groups := Sum.elim (block u (AffineMap.fst.comp A)) (block v (AffineMap.snd.comp A))
  let positions : Bool → V n →ᵃ[F] F := Bool.rec R.toAffineMap L.toAffineMap
  obtain ⟨f, hf⟩ := exists_eval_prod_affine (D := i + j + 2) Finset.univ
    (Sum.elim groups positions) (by simp)
  refine ⟨f, fun x => ?_⟩
  rw [hf, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  rfl

private theorem grid_of_indicators {D : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι → V n} {Y : κ → V n}
    (h : ∀ t : ι × κ, ∃ f : Coeff n D, ∀ z : ι × κ,
      eval f (X z.1 + Y z.2) = if t = z then 1 else 0) :
    GridIndependent D X Y := by
  choose f hf using h
  intro table
  refine ⟨∑ t, table t • f t, ?_⟩
  funext z
  simp [eval_sum_smul Finset.univ table f, hf, mul_ite]

/-- The one-hot coordinates select a pair of groups. On that pair, two dual
coordinates select a single row and column in the joint independent family. -/
theorem grid_interpolate : GridInterpolate := by
  intro n d i j m r s hd π α β X Y hX hY hind
  subst d
  let A : V n →ᵃ[F] GridLabel i j m := π.toAffineMap -ᵥ AffineMap.const F (V n) (α + β)
  have label (u v k l) : A (X u k + Y v l) = (gridOneHot u, gridOneHot v) := by
    change π (X u k + Y v l) - (α + β) = _
    rw [map_add, hX, hY, add_add_add_comm, add_sub_cancel_left]
    exact Prod.ext (add_zero _) (zero_add _)
  apply grid_of_indicators
  rintro ⟨⟨u, k⟩, ⟨v, l⟩⟩
  obtain ⟨L, hL⟩ := coordinate_form (hind u v) (Sum.inl k)
  obtain ⟨R, hR⟩ := coordinate_form (hind u v) (Sum.inr l)
  obtain ⟨f, hf⟩ := eval_cell_product A u v L R
  refine ⟨f, ?_⟩
  rintro ⟨⟨u', k'⟩, ⟨v', l'⟩⟩
  change eval f (X u' k' + Y v' l') = _
  rw [hf, label, one_hot_product, one_hot_product]
  by_cases hu : u = u'
  · subst u'
    by_cases hv : v = v'
    · subst v'
      rw [map_add, map_add, ← Sum.elim_inl (X u) (Y v) k', ← Sum.elim_inr (X u) (Y v) l',
        hL, hL, hR, hR]
      by_cases hk : k = k' <;> simp [hk]
    · simp [hv]
  · simp [hu]

end PolynomialSums
