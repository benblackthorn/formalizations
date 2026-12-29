module

public import Cyc22BandEightConstantRank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
namespace ConstantMasks

open Legendre.Kary.Signed.Laurent.FourierNewton
open scoped Classical
attribute [local irreducible] ConstantRows.rows original

/-- Only the original, ordered, constant-column part of width eight
with majority sizes (6,5) and zero repeated column keys. -/
@[expose] noncomputable def constantPositive (q : C22ProjectiveRoot) : Finset Masks := by
  classical
  exact (positiveSites q 8 8).filter fun T =>
    majority T.1 = 6 ∧ majority T.2 = 5 ∧ doubles T.2 = 0 ∧
      T.2 ∈ ConstantColumns.columns

theorem constantPositive_mem {q : C22ProjectiveRoot} {U V : Shore} :
    (U,V) ∈ constantPositive q ↔
      (U,V) ∈ positiveSites q 8 8 ∧ majority U = 6 ∧ majority V = 5 ∧
      doubles V = 0 ∧ V ∈ ConstantColumns.columns := by
  classical
  rw [constantPositive,Finset.mem_filter]

theorem original_subset_constantPositive (q : C22ProjectiveRoot) :
    original ⊆ constantPositive q := by
  rintro ⟨U,V⟩ ht
  obtain ⟨hshape,hfit,hshapeSwap,hfitSwap,hu,hv,_,hzero⟩ := admissible ht
  have hpos : (U,V) ∈ positiveSites q 8 8 := by
    rw [positiveSites, Finset.mem_filter]
    refine ⟨hshape, ?_, (ConstantFourier.rank_loss q ht).2⟩
    exact hfit
  exact constantPositive_mem.mpr ⟨hpos,hu,hv,hzero,(mem_original.mp ht).2⟩

/-- The sole pending input is the actual reverse inclusion's row conclusion.
The forward inclusion uses the previous same-q complex rank-drop proof. -/
theorem constantPositive_eq_original_of_rows (q : C22ProjectiveRoot)
    (reverse_rows : ∀ {U V : Shore}, (U,V) ∈ positiveSites q 8 8 →
      majority U = 6 → majority V = 5 → doubles V = 0 →
      V ∈ ConstantColumns.columns → U ∈ ConstantRows.rows) :
    constantPositive q = original := by
  apply Finset.Subset.antisymm
  · rintro ⟨U,V⟩ h
    obtain ⟨pos,hu,hv,hzero,hc⟩ := constantPositive_mem.mp h
    exact mem_original.mpr ⟨reverse_rows pos hu hv hzero hc,hc⟩
  · exact original_subset_constantPositive q

end ConstantMasks
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
