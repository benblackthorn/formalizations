module

public import RFT41OrdinaryCoordinates
public import Mathlib.Analysis.Convex.Contractible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive Convexity
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (n : ℕ)

/-- Straight contraction to the chosen vertex, in the actual topological simplex. -/
noncomputable abbrev slide (t : unitInterval) (x : simplexQ.{u} n) : simplexQ.{u} n :=
  raiseQ n (convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (lowerQ n x) (lowerQ n (vertexQ.{u} n)))

theorem slide_co (t : unitInterval) (x : simplexQ.{u} n) (i : Fin (n + 1)) :
    coQ n (slide n t x) i =
      (1 - (t : ℝ)) * coQ n x i + (t : ℝ) * coQ n (vertexQ.{u} n) i := by
  simp only [coQ, lowerQ, unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem slide_zero (x : simplexQ.{u} n) : slide n 0 x = x := by
  apply coQ_ext
  intro i
  simp [slide_co]

theorem slide_one (x : simplexQ.{u} n) : slide n 1 x = vertexQ n := by
  apply coQ_ext
  intro i
  simp [slide_co]

theorem slide_cont :
    Continuous (fun p : unitInterval × simplexQ.{u} n => slide n p.1 p.2) := by
  apply continuous_to_simplex
  intro i
  simp only [slide_co]
  have ht : Continuous (fun p : unitInterval × simplexQ.{u} n => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  exact ((continuous_const.sub ht).mul ((coQ_cont n i).comp continuous_snd)).add
    (ht.mul continuous_const)

theorem simplex_contractible : ContractibleSpace (simplexQ.{u} n) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨vertexQ n, ⟨?_⟩⟩
  exact ⟨⟨fun p => slide n p.1 p.2, slide_cont n⟩, slide_zero n, slide_one n⟩

theorem interval_contractible : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
