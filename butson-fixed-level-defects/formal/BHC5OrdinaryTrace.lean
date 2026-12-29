module

public import BHC5HaarProjector
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/-! Diagonal tensor action. There is ONE group element g throughout
the product. At r = 0 the sole empty word has trace 1; this convention
does not assert any least-level claim for the empty tensor. -/

noncomputable section
open MeasureTheory
namespace Butson.SheetMeasure.Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal action on a tensor power with one copy of the matrix at each position. -/
@[expose] def tensor (r : ℕ) :
    Matrix ι ι ℂ →* Matrix (Fin r → ι) (Fin r → ι) ℂ where
  toFun A := Matrix.of fun i j => ∏ t : Fin r, A (i t) (j t)
  map_one' := by
    apply Matrix.ext
    intro i j
    change (∏ t : Fin r, (1 : Matrix ι ι ℂ) (i t) (j t)) =
      (1 : Matrix (Fin r → ι) (Fin r → ι) ℂ) i j
    simp only [Matrix.one_apply, Fintype.prod_ite_zero, Finset.prod_const, one_pow, funext_iff]
  map_mul' := by
    intro A B
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum (κ := fun _ : Fin r => ι)
      (fun t k => A (i t) k * B k (j t))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

theorem tensor_trace (r : ℕ) (A : Matrix ι ι ℂ) :
    (tensor r A).trace = A.trace ^ r := by
  change (∑ i : Fin r → ι, ∏ t : Fin r, A (i t) (i t)) =
    (∑ k : ι, A k k) ^ r
  have h := Fintype.prod_sum (κ := fun _ : Fin r => ι) (fun _ k => A k k)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm

variable {G : Type*} [Group G]

/-- Dimension of the fixed space of the ordinary diagonal tensor action. -/
@[expose] def ordinary (A : G →* Matrix ι ι ℂ) (r : ℕ) : ℕ :=
  Module.finrank ℂ (fixed ((tensor r).comp A))

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

theorem ordinary_trace (A : G →* Matrix ι ι ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j) (r : ℕ) :
    (ordinary A r : ℂ) = average μ (fun g => (A g).trace ^ r) := by
  have c : ∀ i j, Continuous fun g => ((tensor r).comp A) g i j := by
    intro i j
    change Continuous fun g => ∏ t : Fin r, A g (i t) (j t)
    exact continuous_finsetProd Finset.univ (f := fun t g => A g (i t) (j t))
      (fun t _ => ca _ _)
  have h := fixed_trace μ ((tensor r).comp A) c
  simpa only [ordinary, MonoidHom.comp_apply, tensor_trace] using h

end Butson.SheetMeasure.Moments
end
