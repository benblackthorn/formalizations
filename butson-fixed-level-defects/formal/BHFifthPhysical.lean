module

public import BHT11FifthGapStatement
public import BHP12KeyCanonical
public import BHT11ClockDetect

import BHPrintedPairProfiles
import BHP12BlockSolution
import BHBalancedTurn
import BHT11ShiftPair
import BHT11ShiftGram
import BHP8SiteFixed
import BHClockIndexTransport

/-! Fix the column order at the seed, then retain the same Fourier word
on the two sides of the physical transpose calculation. -/

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

namespace Butson.Fifth.Partner

open Quintic
open BHP3Rect.Numbered (rows)
open BHT11FifthGap (board root)
open BHP12Maximum.KeyFirst (indexed)
open SheetMeasure
open SheetMeasure.Moments (tensor)
open PrimeClock (paired)
open scoped ComplexConjugate

noncomputable section

private def flip (r : ℕ) : Equiv.Perm (BHT11FifthGap.Axis r) :=
  Equiv.prodCongr (Equiv.prodComm F F) (Equiv.refl _)

private theorem relation (π : Profile) (r : ℕ) :
    board (matrix π) r = BHP12Block.turn (flip r) (Equiv.refl _)
      (paired (p := 5) (r := r) (indexed π) root) := by
  rw [BHPrintedPair.Transfer.Quintic.every_profile]
  apply Matrix.ext
  intro i j
  change BHP12Block.board π i.1 j.1 * (∏ t : Fin r, root ^ (i.2 t * j.2 t).val) =
    indexed π (j.1.2,j.1.1) i.1 * (∏ t : Fin r, root ^ (j.2 t * i.2 t).val)
  rw [BHP12Block.relation]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun t _ => by rw [mul_comm])

variable {K : Type} [Field K]

/-- The amplitude equations after tensoring with the Fourier word have the chart's rank. -/
theorem full (σ : K →+* ℂ) (π : Profile) (r : ℕ) :
    BHT11Amplify.full σ (board (matrix π) r) = Module.finrank K
      (rows σ (paired (p := 5) (r := r) (indexed π) root)) := by
  let A := paired (p := 5) (r := r) (indexed π) root
  have hz : IsPrimitiveRoot root 5 := DirectionLaw.positive_primitive 5
  have hb : Physical.Balanced (indexed π) := ShiftChart.balanced hz π (fun _ _ => 0)
  have hA : Physical.Balanced A := ShiftChart.paired_balanced hz hb r
  exact turned_full σ hA (flip r) (relation π r) ((0,0),fun _ => 0) rfl

private theorem seed_rank (σ : K →+* ℂ) (π : Profile) :
    BHP12Block.full σ (BHP12Block.board π) 1 = Module.finrank K (rows σ (indexed π)) := by
  have eq : tensor 1 (indexed π) = ClockPlacement.pull ℂ
      (EightMoment.lastOnly Index) (indexed π) := by
    apply Matrix.ext
    exact EightMoment.singleton_entry (indexed π)
  rw [(BHP12Block.every_tuple σ π 1).1, eq]
  exact ClockPlacement.full_rank _ _ _

/-- The one-letter power and the bare chart use identical ordered phase constraints. -/
theorem seed (π : Profile) :
    R π 1 = Module.finrank ℝ (rows Complex.ofRealHom (indexed π)) ∧
    S π 1 = Module.finrank ℚ (rows (Rat.castHom ℂ) (indexed π)) := by
  rw [BHPrintedPair.Transfer.Quintic.real, BHPrintedPair.Transfer.Quintic.rational,
    BHPrintedPair.P12.R, BHPrintedPair.P12.S]
  exact ⟨congrArg Nat.cast (seed_rank Complex.ofRealHom π),
    congrArg Nat.cast (seed_rank (Rat.castHom ℂ) π)⟩

end

end Butson.Fifth.Partner
