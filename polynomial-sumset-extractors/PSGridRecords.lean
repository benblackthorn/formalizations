module

public import PSGridCountData
import Mathlib.Algebra.Field.ZMod

/-! Counting grid records in coordinates on the two linear spans. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem list_coordinates {n a R : ℕ} (X : Fin R → V n)
    (hX : spanDim (Set.range X) = a) :
    ∃ (A : V a →ₗ[F] V n) (x : Fin R → V a), X = fun i => A (x i) := by
  let T := Submodule.span F (Set.range X)
  let e : V a ≃ₗ[F] T := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hX.symm)
  let v (i : Fin R) : T := ⟨X i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨T.subtype.comp e.toLinearMap, fun i => e.symm (v i), ?_⟩
  funext i
  change X i = (e (e.symm (v i)) : V n)
  rw [e.apply_symm_apply]

private theorem card_maps_from_word (a : ℕ) (E : Type) [AddCommGroup E] [Module F E] :
    Nat.card (V a →ₗ[F] E) = Nat.card E ^ a := by
  let e : (Fin a → E) ≃ₗ[F] (V a →ₗ[F] E) := (Pi.basisFun F (Fin a)).constr F
  rw [Nat.card_congr e.symm.toEquiv, Nat.card_fun, Nat.card_fin]

private abbrev GridParameters (n k a b R S : ℕ) :=
  (V a →ₗ[F] V n) × (V b →ₗ[F] V n) × (V a →ₗ[F] V b →ₗ[F] F) ×
    (Fin R → V a) × (Fin S → V b) × (Fin R → V k) × (Fin S → V k) × V R × V S

private theorem card_grid_parameters (n k a b R S : ℕ) :
    Nat.card (GridParameters n k a b R S) = 2 ^ gridBits n k a b R S := by
  have hF : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simp only [GridParameters, Nat.card_prod, card_maps_from_word, V, Nat.card_fun, Nat.card_fin,
    hF, ← Nat.pow_mul, ← Nat.pow_add]
  rw [gridBits, Nat.mul_add, Nat.mul_add k]
  ac_rfl

/-- At fixed list lengths and span dimensions, at most `2 ^ gridBits n k a b R S` records
cover all pairs of lists and their correction tables. -/
theorem grid_record_bound : GridRecordBound := by
  intro n k a b R S
  let decode : GridParameters n k a b R S →
      (Fin R → V n) × (Fin S → V n) × (Fin R × Fin S → F)
    | (A, B, M, x, y, U, W, r, s) =>
      (fun i => A (x i), fun j => B (y j),
        fun z => M (x z.1) (y z.2) + U z.1 ⬝ᵥ W z.2 + r z.1 + s z.2)
  have count := card_grid_parameters n k a b R S
  have : Finite (GridParameters n k a b R S) :=
    Nat.finite_of_card_ne_zero (by rw [count]; exact pow_ne_zero _ (by decide))
  let := Fintype.ofFinite (GridParameters n k a b R S)
  refine ⟨Finset.univ.image decode, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, count]
  · intro X Y hX hY L U W r s
    obtain ⟨A, x, rfl⟩ := list_coordinates X hX
    obtain ⟨B, y, rfl⟩ := list_coordinates Y hY
    exact Finset.mem_image.mpr
      ⟨(A, B, L.compl₁₂ A B, x, y, U, W, r, s), Finset.mem_univ _, rfl⟩

end PolynomialSums
