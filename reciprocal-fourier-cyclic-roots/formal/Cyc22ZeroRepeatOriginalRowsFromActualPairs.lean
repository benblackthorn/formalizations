module

public import Cyc22ZeroRepeatActualOrderedRowCoordinates
public import Cyc22ZeroRepeatOriginalRowsTerminal

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators
open AdjFold.Twelve (opp)
open AdjFold.Twelve.DoubleIndex (Pairs)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

/-- The ordered Y coordinates are read directly from their physical labels;
the row center is the original omitted set's mean. -/
theorem original_minority_parameters {Yset : Finset K} (Y : Fin 2 ≃ ↥Yset) (o : K) :
    let δ := ((Y 0).val+(Y 1).val)/2-o
    let y := ((Y 0).val-(Y 1).val)/2
    y ≠ 0 ∧ (Y 0).val = o+δ+y ∧ (Y 1).val = o+δ-y := by
  dsimp
  have distinct : (Y 0).val ≠ (Y 1).val := fun e =>
    (by decide : (0 : Fin 2) ≠ 1) (Y.injective (Subtype.ext e))
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact distinct (sub_eq_zero.mp ((div_eq_zero_iff.mp eq).resolve_right (by decide)))
  · field_simp [(by decide : (2 : K) ≠ 0)]
    ring
  · field_simp [(by decide : (2 : K) ≠ 0)]
    ring

attribute [local irreducible] rows

private theorem e3_of_actual_cubic {S : Finset K} (r : OmittedFive S)
    (hS : S.card = 5) (δ y : K) (p2 : r.p2 = 2*(y^2-δ^2))
    (cubic : 3*r.p3 = 2*δ*r.p2) : r.e3 = 2*δ*(δ^2-y^2) := by
  rw [r.newton_three hS,p2] at cubic
  have h : (9 : K)*(r.e3-2*δ*(δ^2-y^2)) = 0 := by
    have hchar : (22 : K) = 0 := by decide
    linear_combination cubic - δ*(δ^2-y^2)*hchar
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide))

/-- Terminal using one same-angle physical coefficient family on the original
row set, original minority slots, and original opposite-column ordering.
There is no positivity hypothesis here and no assumption of row grades. -/
theorem original_rows_of_actual_paired_coefficients
    {U V : Shore} (hV : V ∈ ConstantColumns.columns)
    (a beta : Fin 2) (p : Pairs) (hm : keys U (opp a) = p.val)
    (hb : (keys V beta).card = 5) (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (Z : Fin 5 ≃ ↥((keys U a)ᶜ)) (Y : Fin 2 ≃ ↥(keys U (opp a)))
    (H : let W := originalOppositeFrame hV
      Fin 3 ≃ ↥((keys V W.beta ∪ keys V (opp W.beta))ᶜ))
    (R : let W := originalOppositeFrame hV
      OrderedThreeFrame (fun i => (Z i).val) (fun i => (H i).val)
        (![W.x,W.y,W.z] : Fin 3 → K) (omittedCenter ((keys U a)ᶜ)) W.o W.eps)
    (rowSet : R.rowSet = (keys U a)ᶜ)
    (zero : let W := originalOppositeFrame hV
      ∀ d < 16, (expPairedMainAfter (fun i => (Z i).val) (fun i => (H i).val)
        (![W.x,W.y,W.z] : Fin 3 → K) (Y 0).val (Y 1).val).coeff d = 0) :
    U ∈ rows := by
  let W := originalOppositeFrame hV
  let o := omittedCenter ((keys U a)ᶜ)
  let δ := ((Y 0).val+(Y 1).val)/2-o
  let y := ((Y 0).val-(Y 1).val)/2
  have ⟨hy,y0,y1⟩ := original_minority_parameters Y o
  have inj : Function.Injective (fun i => (Z i).val) := fun _ _ e =>
    Z.injective (Subtype.ext e)
  have translated : ∀ d < 16, (expPairedMainAfter (fun i => (Z i).val)
      (fun i => (H i).val) (![W.x,W.y,W.z] : Fin 3 → K) (o+δ+y) (o+δ-y)).coeff d = 0 := by
    intro d hd
    rw [← y0,← y1]
    exact zero d hd
  obtain ⟨e2,p2,p3,e4⟩ :=
    actual_ordered_row_cubic_quartic hV beta hb sep _ inj o δ y hy H R translated
  have e3 := e3_of_actual_cubic R.r R.cardR δ y p2 p3
  have center : o = omittedCenter R.rowSet := (congrArg omittedCenter rowSet).symm
  exact original_rows_of_ordered_three_frame a p hm _ _ _ o W.o W.eps δ y
    R rowSet center Y y0 y1 e2 e3 e4

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
