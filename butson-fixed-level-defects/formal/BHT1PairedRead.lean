module

public import BHT1PairedUnit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


public section

/- Read an ordinary matrix and its derivative back out of the paired
   representation. One fixed all-ones vector suffices; no generic
   projective kernel or finite-determinant hypothesis occurs here. -/
namespace Butson.TensorScale.Local

open scoped ComplexConjugate

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem read_row (A : G →* Matrix ι ι ℂ)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (g : G) (i j k : ι) :
    (∑ l : ι, pairAction A g (i,k) (j,l)) = A g i j := by
  have row : (∑ l : ι, A g k l) = 1 := by
    simpa only [Matrix.mulVec,dotProduct,mul_one] using congrFun (ones g) k
  change (∑ l : ι, A g i j * conj (A g k l)) = A g i j
  rw [← Finset.mul_sum,← map_sum,row,map_one,mul_one]

end Butson.TensorScale.Local
