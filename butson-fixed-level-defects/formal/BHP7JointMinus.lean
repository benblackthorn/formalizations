module

public import BHP7JointMinusInput

import BHP7JointMinusPivotA
import BHP7JointMinusPivotB
import BHP7JointMinusMiddleA
import BHP7JointMinusMiddleB
import BHP7JointMinusSchur0
import BHP7JointMinusSchur1
import BHP7JointMinusSchur2
import BHP7JointMinusSchur3
import BHP7JointMinusSchur4
import BHP7JointMinusSchur5

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

theorem pivot : ∀ i : Fin 34, RowCheck.Prefix data.pivotL (Input.pivotR 288) i 34 :=
  cover34 (fun i => RowCheck.Prefix data.pivotL (Input.pivotR 288) i 34)
    pivot00 pivot01 pivot02 pivot03 pivot04 pivot05
    pivot06 pivot07 pivot08 pivot09 pivot10 pivot11
    pivot12 pivot13 pivot14 pivot15 pivot16 pivot17
    pivot18 pivot19 pivot20 pivot21 pivot22 pivot23
    pivot24 pivot25 pivot26 pivot27 pivot28 pivot29
    pivot30 pivot31 pivot32 pivot33

theorem middle : ∀ i : Fin 34, RowCheck.Prefix data.middleL data.middleR i 2 :=
  cover34 (fun i => RowCheck.Prefix data.middleL data.middleR i 2)
    middle00 middle01 middle02 middle03 middle04 middle05
    middle06 middle07 middle08 middle09 middle10 middle11
    middle12 middle13 middle14 middle15 middle16 middle17
    middle18 middle19 middle20 middle21 middle22 middle23
    middle24 middle25 middle26 middle27 middle28 middle29
    middle30 middle31 middle32 middle33

theorem schur : ∀ x, RowCheck.Prefix data.schurL data.schurR x 2 :=
  coverJ (fun x => RowCheck.Prefix data.schurL data.schurR x 2)
    (cover6 (fun i => ∀ j : Fin 6, ∀ k : Fin 4, slot i j k)
      stripe0 stripe1 stripe2 stripe3 stripe4 stripe5)

/-- Joint radial pivot identities with 34 pivots, two free coordinates and scale 288. -/
def ticket : Digits.Six.JointTicket false 34 2 288 :=
  data.ticket pivot middle schur

end Butson.EightGap.Spin.JointMinus
end
