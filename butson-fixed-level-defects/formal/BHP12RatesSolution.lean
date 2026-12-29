module

public import BHP12RatesStatement
public import BHT11BaseAdapter
public import BHC5OrdinaryTrace
public import BHP3OrderedCells
public import BHLinearDephase

import BHP12FamilyGauge
import BHP12OrdinarySizes
import BHP12ModelOptimizer
import BHP12TraceGauge
import Mathlib.Data.Fintype.Card

public section

/- The candidate statement does not import this file or any control.
   Both spans are spans of submodule carriers, separately over each field. -/
namespace BHP12Rates.Solution
open Butson.DirectionLaw (seed positive)
open Butson.ShiftChart.BaseComparison (exceptional)
open Butson.SheetMeasure.Moments (tensor)
open Butson.LinearDephase (anchored)
open Butson.DirectionLaw.Exceptional.PowerTrace (N gauge cut Rates rates cut_limit)
open Butson.DirectionLaw.Optimizer (exceptional_orders)
open Butson.DirectionLaw.Optimizer.Monomial (physical_sizes)
open Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
  (fields fullR fullQ anchoredPair same_gauge)
open Filter
open BHP3Rect.Numbered (rows)

theorem literal_seed : base = seed (positive 5) exceptional := by
  apply Matrix.ext
  intro i j
  change root ^ (i.2 * j.2 + j.1 * column j.2 i.1).val =
    root ^ (i.2 * j.2 + j.1 * exceptional j.2 i.1).val
  rw [Butson.ShiftChart.BaseComparison.exceptional_at]; rfl

theorem literal_tower (r : ℕ) :
    tower r = tensor r (seed (positive 5) exceptional) := by
  rw [← literal_seed]; rfl

variable {K : Type} [Field K]

theorem row_carrier (σ : K →+* ℂ) (r : ℕ) :
    rowSet σ r =
      (rows σ (tensor r (seed (positive 5) exceptional)) :
        Set (Matrix (Word r) (Word r) K)) := by
  rw [← literal_tower r]; rfl

theorem anchor_carrier (σ : K →+* ℂ) (r : ℕ) :
    anchorSet σ r =
      (((rows σ (tensor r (seed (positive 5) exceptional)) ⊓ anchored K (zeroWord r)) :
          Submodule K (Matrix (Word r) (Word r) K)) :
        Set (Matrix (Word r) (Word r) K)) := by
  rw [← literal_tower r]; rfl

theorem full_read (σ : K →+* ℂ) :
    fullRank σ = fun r =>
      Module.finrank K (rows σ (tensor r (seed (positive 5) exceptional))) := by
  funext r
  unfold fullRank
  rw [row_carrier σ r, Submodule.span_eq]

theorem first_read (σ : K →+* ℂ) :
    firstRank σ = fun r =>
      Module.finrank K ↥(rows σ (tensor r (seed (positive 5) exceptional)) ⊓
        anchored K (zeroWord r)) := by
  funext r
  unfold firstRank
  rw [anchor_carrier σ r, Submodule.span_eq]

/- The two fields use the same exceptional tuple and the same common
   anchor. The image-size computation is independent of maximality. -/
private theorem common_rates (a : ∀ r : ℕ, Word r) :
    Rates (fullR exceptional) (fullQ exceptional) ∧
    Rates (fun r => (anchoredPair exceptional r (a r)).1)
      (fun r => (anchoredPair exceptional r (a r)).2) ∧
    ∀ᶠ r in atTop, gauge r < fullR exceptional r ∧ gauge r < fullQ exceptional r := by
  obtain ⟨he,hj⟩ := fields exceptional
  rw [(physical_sizes exceptional).1, exceptional_orders.1,
    show ((10 : ℕ) : ℝ) = 10 by norm_num] at he
  rw [(physical_sizes exceptional).2, exceptional_orders.2,
    show ((6635520 : ℕ) : ℝ) = 6635520 by norm_num] at hj
  have cuts (r : ℕ) :
      (anchoredPair exceptional r (a r)).1 = cut (fullR exceptional) r ∧
      (anchoredPair exceptional r (a r)).2 = cut (fullQ exceptional) r := by
    have n : Fintype.card Axis = 25 := by
      change Fintype.card (ZMod 5 × ZMod 5) = 25
      rw [Fintype.card_prod, ZMod.card]
    have sz : Fintype.card (Word r) = N r := by
      change Fintype.card (Fin r → Axis) = N r
      rw [Fintype.card_fun, Fintype.card_fin, n]; rfl
    have d : fullR exceptional r =
          (2 * Fintype.card (Word r) - 1) + (anchoredPair exceptional r (a r)).1 ∧
        fullQ exceptional r =
          (2 * Fintype.card (Word r) - 1) + (anchoredPair exceptional r (a r)).2 :=
      same_gauge exceptional r (a r)
    rw [sz] at d
    simp only [cut, gauge, d.1, d.2, Nat.add_sub_cancel_left, and_self]
  have e : (fun r => (anchoredPair exceptional r (a r)).1) = cut (fullR exceptional) :=
    funext fun r => (cuts r).1
  have j : (fun r => (anchoredPair exceptional r (a r)).2) = cut (fullQ exceptional) :=
    funext fun r => (cuts r).2
  have ce := cut_limit (by norm_num : (0 : ℝ) < 1 / 10) he
  have cj := cut_limit (by norm_num : (0 : ℝ) < 1 / 6635520) hj
  rw [e, j]
  exact ⟨rates he hj, rates ce.1 cj.1, ce.2.and cj.2⟩

theorem rates_only : BHP12Rates.statement := by
  have h := common_rates zeroWord
  unfold BHP12Rates.statement
  rw [full_read Complex.ofRealHom, full_read (Rat.castHom ℂ),
    first_read Complex.ofRealHom, first_read (Rat.castHom ℂ)]
  exact ⟨h.1.real_limit, h.1.rational_limit, h.1.ratio, h.2.1.ratio⟩

end BHP12Rates.Solution
