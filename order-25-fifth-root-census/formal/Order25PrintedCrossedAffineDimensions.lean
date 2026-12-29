module

public import Order25OrbitAffineAverage
public import Order25PrintedCrossedAffineStatement
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod

/-! Compute the fixed dimensions for the crossed affine types. -/

public section

namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

open TransposeJoin

/-- The crossed substitution on the original nine coefficients of degrees 2 through 4. -/
def jLinear (t z : Five) : Grid →ₗ[Five] Grid where
  toFun := J t z
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp [J, right, tr, shift] <;> ring
  map_smul' a x := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp [J, right, tr, shift, smul_eq_mul] <;> ring

private theorem mem_crossedKernel (t z : Five) (x : Grid) :
    x ∈ LinearMap.ker (jLinear t z - LinearMap.id) ↔ J t z x = x := by
  rw [LinearMap.mem_ker]
  change J t z x - x = 0 ↔ J t z x = x
  exact sub_eq_zero

private def crossedKernelEquiv (t z : Five) :
    (LinearMap.ker (jLinear t z - LinearMap.id)) ≃ Fixed (J t z) where
  toFun x := ⟨x.val, ((mem_crossedKernel t z x.val).mp x.property).symm⟩
  invFun x := ⟨x.val, (mem_crossedKernel t z x.val).mpr x.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact dimension, for each labelled affine substitution, not just a histogram. -/
theorem crossed_finrank (t z : Five) (ht : t ≠ 0) :
    Module.finrank Five (LinearMap.ker (jLinear t z - LinearMap.id)) = freeDim t z := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := LinearMap.ker (jLinear t z - LinearMap.id)
  let : Fintype K := Fintype.ofEquiv (Fixed (J t z)) (crossedKernelEquiv t z).symm
  have cardK : Fintype.card K = 5 ^ freeDim t z :=
    (Fintype.card_congr (crossedKernelEquiv t z)).trans (all_twenty t z ht)
  rw [Module.card_eq_pow_finrank (K := Five), ZMod.card] at cardK
  exact Nat.pow_right_injective (by decide : 1 < (5 : ℕ)) cardK

/-- Fixed dimensions for identity, nonzero translation and slopes −1, 2 and 3 in that order. -/
@[expose] def printedCrossedDimension : Fin 5 → ℕ := ![6, 2, 3, 1, 1]

/-- Numbers of affine maps of those five types among the twenty slope and offset pairs. -/
@[expose] def printedCrossedMultiplicity : Fin 5 → ℕ := ![1, 4, 5, 5, 5]

theorem crossed_type_dimension (c : Aff) :
    Module.finrank Five (LinearMap.ker (jLinear c.1.val c.2 - LinearMap.id)) =
      printedCrossedDimension (crossedType c) := by
  rw [crossed_finrank _ _ c.1.property]
  by_cases h1 : c.1.val = 1
  · by_cases hz : c.2 = 0 <;>
      simp [freeDim, crossedType, printedCrossedDimension, h1, hz]
  · by_cases h4 : c.1.val = 4
    · simp only [freeDim, crossedType, ite_eq_right h1, ite_eq_left h4]; rfl
    · by_cases h2 : c.1.val = 2 <;>
        simp only [freeDim, crossedType, ite_eq_right h1, ite_eq_right h4] <;>
        simp [h2, printedCrossedDimension]

/-- The exact multiplicity on the original 20 slope-offset labels. -/
theorem crossed_type_multiplicity (i : Fin 5) :
    (Finset.univ.filter (fun c : Aff => crossedType c = i)).card =
      printedCrossedMultiplicity i := by
  revert i
  decide

/-- The native linear-kernel dimensions and finite counts on the original affine labels. -/
theorem crossed_affine_native :
    (∀ c : Aff, Module.finrank Five (LinearMap.ker (jLinear c.1.val c.2 - LinearMap.id)) =
      printedCrossedDimension (crossedType c)) ∧
    (∀ i : Fin 5, (Finset.univ.filter (fun c : Aff => crossedType c = i)).card =
      printedCrossedMultiplicity i) :=
  ⟨crossed_type_dimension, crossed_type_multiplicity⟩

/-- Match the manuscript's fixed-space description and ordered multiplicity table. -/
theorem printedCrossedAffine : printedCrossedAffineClaim := by
  constructor
  · intro c
    refine ⟨LinearMap.ker (jLinear c.1.val c.2 - LinearMap.id), ?_, ?_⟩
    · intro x
      exact (mem_crossedKernel c.1.val c.2 x).trans eq_comm
    · exact crossed_affine_native.1 c
  · exact crossed_affine_native.2

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
end
