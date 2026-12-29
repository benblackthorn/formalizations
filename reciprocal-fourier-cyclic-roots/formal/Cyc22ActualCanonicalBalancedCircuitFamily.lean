module

public import Cyc22ActualBalancedIndecomposableNoColoop
public import Cyc22ActualProperBalancedCyclicFlatCircuit
public import Mathlib.Data.Finset.Powerset

public section

/-! The canonical finite family uses the original C22 labels. Its membership is precisely dense,
proper and balanced, not membership in a supplied or archived list. Nothing is evaluated or
counted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Filter the finite powerset of all original tags by the exact
dense, proper and balanced membership proposition. -/
def c22ActualCanonicalDenseBalancedLabels (q : C22ProjectiveRoot) :
    Finset (Finset FourierTag22) := by
  classical
  exact (Finset.univ : Finset FourierTag22).powerset.filter (fun E =>
    IsDenseProperRankFlat (c22PhysicalProjectiveDecone q).centralRank 22 E ∧
      (∑ i ∈ E, (c22PhysicalProjectiveDecone q).weight i) = 0)

theorem mem_c22ActualCanonicalDenseBalancedLabels
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) :
    E ∈ c22ActualCanonicalDenseBalancedLabels q ↔
      IsDenseProperRankFlat (c22PhysicalProjectiveDecone q).centralRank 22 E ∧
        (∑ i ∈ E, (c22PhysicalProjectiveDecone q).weight i) = 0 := by
  classical
  simp only [c22ActualCanonicalDenseBalancedLabels, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and]

theorem c22ActualCanonicalDenseBalancedLabels_isCyclicFlat (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hE : E ∈ c22ActualCanonicalDenseBalancedLabels q) :
    C22ActualProperBalancedCyclicFlat q E := by
  obtain ⟨hDense,hBal⟩ := (mem_c22ActualCanonicalDenseBalancedLabels q E).mp hE
  exact ⟨hDense.nonempty,hDense.proper,hBal,hDense.flat,
    c22CentralRank_erase_eq_of_balanced_indecomposable q E hDense.indecomposable hBal⟩

/-- The shared structural properties of every member, before any
boundary normal or size of the family is supplied. -/
theorem c22ActualCanonicalDenseBalancedLabels_circuit (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hE : E ∈ c22ActualCanonicalDenseBalancedLabels q) :
    E.toLeft.card = 11 ∧ E.toRight.card = 11 ∧
      (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card :=
  c22Actual_properBalancedCyclicFlat_circuit q E
    (c22ActualCanonicalDenseBalancedLabels_isCyclicFlat q E hE)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
