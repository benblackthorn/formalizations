module

public import BHAmplificationRational
import Mathlib.LinearAlgebra.Dimension.DivisionRing

public section

/-! The phase gap is the dimension of the real tangent space modulo
the real span of the rational directions. -/

noncomputable section
namespace BHT11Amplify
open Module BHMain.Exceptional

variable {I : Type} [Fintype I] (K : Matrix I I ℂ)

/-- The span over the reals of the rational basis. -/
@[expose] def rationalPart : Submodule ℝ (RealTangent K) :=
  Submodule.span ℝ (Set.range fun i => realize (rationalBasis K i))

/-- Independence is detected by the rational dual basis. -/
theorem rationalPart_dimension :
    finrank ℝ ↥(rationalPart K) = rational K := by
  have hi : LinearIndependent ℝ (fun i => realize (rationalBasis K i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c e i
    have h := congrArg (pair (realize (dual K i))) e
    simp only [map_sum, map_smul, realized_dual, smul_eq_mul, map_zero] at h
    simpa using h
  exact (finrank_span_eq_card hi).trans (slot_count K)

/-- Every rational solution lies in the real span obtained from that basis. -/
theorem rationalPart_mem (X : RatTangent K) : realize X ∈ rationalPart K := by
  let B := rationalBasis K
  have eq : realize X = ∑ i, (Rat.castHom ℝ (B.repr X i)) • realize (B i) := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    have e := congrArg (fun Z : RatTangent K => Rat.castHom ℝ (Z.val a b)) (B.sum_repr X)
    simp only [Submodule.coe_sum, Matrix.sum_apply, Submodule.coe_smul_of_tower,
      Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at e ⊢
    exact e.symm
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Cosets of real tangents modulo the span of rational tangents. -/
abbrev Excess := RealTangent K ⧸ rationalPart K

/-- The dimension of the quotient is the truncated difference in the statement. -/
theorem excess_dimension : finrank ℝ (Excess K) = gap K := by
  have e := (rationalPart K).finrank_quotient_add_finrank
  rw [rationalPart_dimension] at e
  rw [gap, full_space, ← e, Nat.add_sub_cancel]

/-- Rational solutions vanish on passage to the quotient. -/
theorem vanish (X : RatTangent K) : (rationalPart K).mkQ (realize X) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (rationalPart_mem K X)

end BHT11Amplify
