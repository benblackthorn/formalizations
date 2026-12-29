module

public import BHP12KeyCanonical
public import BHP12RatesStatement

import BHP12KeyRanks

public section

/- Compare the marked, positive, ordinary tower to the independent rate
   operand. No convergence theorem or optimizer is imported. -/
noncomputable section
namespace BHP12Maximum.KeyFirst.RateInput
open Butson.SheetMeasure.Moments (tensor)
open Butson.LinearDephase (anchored)
open Butson.ShiftChart.BaseComparison (exceptional)
open BHP3Rect.Numbered (rows)

variable {J : Board}

theorem rank_functions (h : Agrees J distinguished) {K : Type} [Field K] (σ : K →+* ℂ) :
    (fun r : ℕ => Module.finrank K (rows σ (tensor r J))) = BHP12Rates.fullRank σ ∧
    (fun r : ℕ => Module.finrank K ↥(rows σ (tensor r J) ⊓ anchored K (zeroWord r))) =
      BHP12Rates.firstRank σ := by
  constructor
  · funext r
    exact full_rank h σ r
  · funext r
    exact first_rank h σ r

end BHP12Maximum.KeyFirst.RateInput
