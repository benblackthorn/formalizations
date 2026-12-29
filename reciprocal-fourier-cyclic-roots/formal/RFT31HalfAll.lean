module

public import RFT31HalfAt01
public import RFT31HalfAt05
public import RFT31HalfAt09
public import RFT31HalfAt13
public import RFT31HalfAt17
public import RFT31HalfAt21
public import RFT31HalfAt25
public import RFT31HalfAt29

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open AnchorSlot

theorem pairs (i : Fin 29) : both i = true := by
  fin_cases i
  · exact ok01
  · exact ok02
  · exact ok03
  · exact ok04
  · exact ok05
  · exact ok06
  · exact ok07
  · exact ok08
  · exact ok09
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29

theorem guards (i : Fin 29) (b : Bool) : halfGuard (word i b) = true := by
  have h := pairs i
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
