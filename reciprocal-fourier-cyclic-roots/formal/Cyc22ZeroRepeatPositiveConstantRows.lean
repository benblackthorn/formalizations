module

public import Cyc22ZeroRepeatOriginalRowsFromActualPairs
public import Cyc22ZeroRepeatOriginalOrderedFrame
public import Cyc22ZeroRepeatPositiveExpPairs

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)
open AdjFold.Twelve.DoubleIndex (Pairs)
open BandEight.ZeroRepeat
open RF.CyclicRootRoles.At22.ZeroRepeat

attribute [local irreducible] rows ConstantColumns.columns

/-- Actual no-repeat (6,5) positive physical square, with its true constant
column V, forces U to be one of the original classified rows. Every order
is read from the same native positive matrix at q. -/
theorem positive_zero_repeat_constant_rows
    (q : C22ProjectiveRoot) {U V : Shore}
    (pos : (U,V) ∈ positiveSites q 8 8)
    (u6 : majority U = 6) (v5 : majority V = 5) (noRepeat : doubles V = 0)
    (hV : V ∈ ConstantColumns.columns) :
    U ∈ rows := by
  classical
  obtain ⟨a,beta,_,hY,hC,_,sep,_,Z,H,Y,ev⟩ :=
    positive_zero_repeat_integral_eval_zero q pos u6 v5 noRepeat
  let W := originalOppositeFrame hV
  obtain ⟨same,epsSign,_⟩ := frame_matches_positive_columns hV beta hC
  change beta = W.beta at same
  subst beta
  let N := W.minorityOrder
  let R := originalOrderedThreeFrame W epsSign ((keys U a)ᶜ) Z H N sep
  let p : Pairs := ⟨keys U (opp a),Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hY⟩⟩
  have computed := integral_eval_to_exp_pairs_low_zero q _ _ _ _ Z H N Y ev
  have nread : (fun i => (N i).val) = (![W.x,W.y,W.z] : Fin 3 → K) := by
    funext i
    exact W.minorityOrder_read i
  have frameAndSet :
      ∃ R' : OrderedThreeFrame (fun i => (Z i).val) (fun i => (H i).val)
        (![W.x,W.y,W.z] : Fin 3 → K) (omittedCenter ((keys U a)ᶜ)) W.o W.eps,
        R'.rowSet = (keys U a)ᶜ := by
    rw [← nread]
    exact ⟨R,originalOrderedThreeFrame_rowSet W epsSign _ Z H N sep⟩
  obtain ⟨R',rowset⟩ := frameAndSet
  exact original_rows_of_actual_paired_coefficients hV a W.beta p rfl hC sep Z Y H R' rowset
    (by rw [nread] at computed; exact computed)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
