module

public import Cyc22EraseSegrePencilRegular
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

/-- Linear map taking complex coefficients to their combination of the given family. -/
@[expose] def combine (B : ι → R) : (ι → ℂ) →ₗ[ℂ] R where
  toFun f := ∑ i, algebraMap ℂ R (f i) * B i
  map_add' f g := by
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    let E := algebraMap ℂ R
    change (∑ i, E (c * f i) * B i) = c • (∑ i, E (f i) * B i)
    rw [Algebra.smul_def,Finset.mul_sum]
    simp only [E,map_mul,mul_assoc]

/-- Images of the proposed basis elements after specialization. -/
@[expose] def atSlot (s : R) (B : ι → R) (i : ι) := specialize s (B i)
/-- Bijectivity of the linear combination map after specialization. -/
abbrev Frame (s : R) (B : ι → R) : Prop := Function.Bijective (combine (atSlot s B))

/-- Coefficient function supported at a single basis index with value one. -/
@[expose] def cell (i : ι) : ι → ℂ := fun j => if i = j then 1 else 0

theorem rebuild (f : ι → ℂ) : (∑ i, f i • cell i) = f := by
  funext j
  simp [Finset.sum_apply,cell,Pi.smul_apply,smul_eq_mul]

theorem lift_frame (s : R) (e : (ι → ℂ) ≃ₗ[ℂ] Fibre s) :
    ∃ B : ι → R, Frame s B := by
  let B := fun i => repSpecial s (e (cell i))
  have read (i : ι) : atSlot s B i = e (cell i) := repSpecial_eq _ _
  have same : (fun x => combine (atSlot s B) x) = (fun x => e x) := by
    funext f
    calc
      _ = e (∑ i, f i • cell i) := by
        rw [map_sum]
        change (∑ i, algebraMap ℂ (Fibre s) (f i) * atSlot s B i) = _
        apply Finset.sum_congr rfl
        intro i _
        rw [read,map_smul,Algebra.smul_def]
      _ = e f := by rw [rebuild]
  refine ⟨B,?_⟩
  change Function.Bijective (fun x => combine (atSlot s B) x)
  rw [same]
  exact e.bijective

theorem lift_special (s : R) [Module.Finite ℂ (Fibre s)] :
    ∃ B : Fin (Module.finrank ℂ (Fibre s)) → R, Frame s B := by
  let I := Fin (Module.finrank ℂ (Fibre s))
  have eqn : Module.finrank ℂ (I → ℂ) = Module.finrank ℂ (Fibre s) := by
    change Module.finrank ℂ (Fin (Module.finrank ℂ (Fibre s)) → ℂ) = _
    rw [Module.finrank_pi,Fintype.card_fin]
  let e : (I → ℂ) ≃ₗ[ℂ] Fibre s :=
    LinearEquiv.ofFinrankEq (R := ℂ) (M := I → ℂ) (M' := Fibre s) eqn
  exact lift_frame s e

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
