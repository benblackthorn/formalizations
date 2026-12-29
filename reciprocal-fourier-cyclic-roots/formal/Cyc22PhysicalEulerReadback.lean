module

public import RFProtected_Legendre_Kary_Signed_ProjectiveDeconeLengthInput
public import Cyc22LengthTerms
public import Cyc22ActualCentralResidualCorank

import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.LengthInterface (G subFourier labelledEuler SignedLedger)
open scoped BigOperators

namespace C22Incidence.NativeSignedReceiver

/-- No numerical input: the same primitive-root matrix, with the physical
row and column subtypes unchanged. -/
private theorem rank_read (q : C22ProjectiveRoot) (U V : Finset G) :
    (c22OrderedFourierMinor q U V).rank = (subFourier q.val U V).rank := by
  have same : c22OrderedFourierMinor q U V = subFourier q.val U V := by
    apply Matrix.ext
    intro i j
    erw [c22OrderedFourierMinor_entry]; rfl
  rw [same]
  rfl

private noncomputable def tags : Finset FourierTag22 ≃ Finset G × Finset G :=
  (Finset.sumEquiv (α := Fin 22) (β := Fin 22)).toEquiv

private theorem selected (E : Finset FourierTag22) :
    c22SelectedTaggedLabels E.toLeft E.toRight = E := by
  apply Finset.ext
  rintro (i | j)
  · rw [c22Inl_mem_selectedTaggedLabels,Finset.mem_toLeft]
  · rw [c22Inr_mem_selectedTaggedLabels,Finset.mem_toRight]

private theorem selected_rank (q : C22ProjectiveRoot) (E : Finset FourierTag22) :
    (c22PhysicalProjectiveDecone q).centralRank E =
      (tags E).1.card + (subFourier q.val (tags E).2 (tags E).1ᶜ).rank := by
  let A : Finset G := E.toLeft
  have hc : (Finset.univ : Finset (Fin 22)) \ E.toLeft = (Aᶜ : Finset G) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,A]
    exact Finset.mem_compl.symm
  have hr := c22CentralRank_selectedTaggedLabels q E.toLeft E.toRight
  erw [selected E,rank_read,hc] at hr
  exact hr

/-- The original two-powerset Euler sum is the actual labelled projective
Euler sum; the infinity label is not removed, and neither shore is quotiented.
This separates the historical pointwise identity from all numerical payments. -/
theorem labelled_eq (q : C22ProjectiveRoot) :
    labelledEuler q.val = (c22PhysicalProjectiveDecone q).projectiveRankEuler := by
  unfold labelledEuler ProjectiveDeconeData.projectiveRankEuler
  simp only [Finset.powerset_univ]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_equiv tags
  · intro E
    simp only [Finset.mem_univ,Finset.mem_product,and_self]
  · intro E _
    have hcard : E.card = (tags E).1.card + (tags E).2.card :=
      (Finset.card_toLeft_add_card_toRight (u := E)).symm
    rw [Fintype.card_fin,hcard,selected_rank,Nat.cast_add,Nat.cast_ofNat,sub_add_eq_sub_sub]

/-- Only this bridge converts an actual negative projective Euler value
into the native SignedLedger predicate. The value is not a premise of
the pointwise rank identity above. -/
theorem signed_of_physical (q : C22ProjectiveRoot)
    (h : -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ)) :
    SignedLedger q.val := by
  unfold SignedLedger
  rw [labelled_eq]
  exact h

end C22Incidence.NativeSignedReceiver

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
