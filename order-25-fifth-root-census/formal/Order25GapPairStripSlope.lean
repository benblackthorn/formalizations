module

public import Order25GapPairStripFields
public import Mathlib.Algebra.Field.ZMod
import Order25LinesEntries

public section

/- The middle coefficient is -3 a³ e², not -3 a e².
   Pull back to the original exceptional slot (s,k)=(a+1,4). -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_unit)

/-- Convert centered labels to their original row and fibre coordinates. -/
@[expose]
def slot (u v : F) : Axis := (u+1,v+4)
/-- The physical block at centered fibre v on the line u = a + cv. -/
@[expose]
def line (a c v : F) : Axis := slot (a+v*c) v

theorem ordinary_port (u v : F) (hv : v ≠ 0) : port (v+4) (u+1) = u+1 := by
  have ne : v+4 ≠ 4 := by
    intro h
    exact hv (add_right_cancel (show v+4=0+4 by rw [zero_add,h]))
  simp only [port,ite_eq_right ne]

theorem exceptional_port : ∀ u : F, port 4 (u+1) = 1+u^3 := by decide

/-- Recover the regular slope from the cubed row labels at the exceptional fibre. -/
def inverseSlope (a e h : F) : F := (a-(a^3-h*e)^3)/h

theorem incidence (a e h : F) (hh : h ≠ 0) :
    a^3-(a-h*inverseSlope a e h)^3=h*e := by
  have mul : h*inverseSlope a e h=a-(a^3-h*e)^3 :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hh)
  have undo : ∀ t : F, (t^3)^3=t := by decide
  rw [mul,sub_sub_cancel,undo]
  ring

theorem slope_nz (a e h : F) (he : e ≠ 0) (hh : h ≠ 0) :
    inverseSlope a e h ≠ 0 := by
  intro bad
  have eqn := incidence a e h hh
  rw [bad,mul_zero,sub_zero,sub_self] at eqn
  exact mul_ne_zero hh he eqn.symm

theorem slope_exp (a e h : F) (hh : h ≠ 0) :
    inverseSlope a e h = 3*a^2*e - 3*a^3*e^2*h + e^3*h^2 := by
  unfold inverseSlope
  apply (div_eq_iff hh).mpr
  calc
    _ = a-a^9 + 3*a^6*h*e - 3*a^3*h^2*e^2 + h^3*e^3 := by ring
    _ = _ := by
      rw [(show ∀ t : F, t^9=t by decide) a,(show ∀ t : F, t^6=t^2 by decide) a]
      ring

theorem curvature (a e : F) :
    inverseSlope a e 3 - 2*inverseSlope a e 2 + inverseSlope a e 1 = 2*e^3 := by
  rw [slope_exp a e 3 (by decide),slope_exp a e 2 (by decide),slope_exp a e 1 one_ne_zero]
  ring

/-- In uncentered labels the bad slope selects row 1 instead of 4 at
    key 3. Both arrows end at the same key and row, but not frequency. -/
theorem slope_test :
    inverseSlope 2 1 1 = 4 ∧
    (3*(2:F)^2*1 - 3*2*1^2*1 + 1^3*1^2) = 2 ∧
    line 2 4 (-1)=(4,3) ∧ line 2 2 (-1)=(1,3) ∧ slot 2 0=(3,4) ∧
    outFreq 1 (4,3) (3,4)=(1,4) ∧ inFreq 1 (4,3) (3,4)=(1,1) ∧
    outFreq 1 (1,3) (3,4)=(1,2) ∧ inFreq 1 (1,3) (3,4)=(1,3) ∧
    inFreq 1 (1,3) (3,4) ≠ (1,1) := by
  unfold inverseSlope
  rw [div_one]
  decide

theorem meeting {d : Sheet} {x : Modes} (all : Common d x)
    (p a c h e : F) (hp : p ≠ 0) (hh : h ≠ 0) (hit : a^3-(a-h*c)^3=h*e) :
    x (line a c (-h)) (p,p*c) =
      tone (-((p/h)*cross d (line a c (-h)) (slot a 0))) * x (slot a 0) (p,p*e) := by
  have step : p/h*h=p := div_mul_cancel₀ _ hh
  have head : 0+4-(-h+4)=h := by ring
  have tail : a+1-(a+(-h)*c+1)=h*c := by ring
  have last : 1+a^3-(1+(a+(-h)*c)^3)=h*e := by
    calc
      _ = a^3-(a-h*c)^3 := by ring
      _ = _ := hit
  have first : outFreq (p/h) (line a c (-h)) (slot a 0)=(p,p*c) := by
    simp only [line,slot,outFreq,ordinary_port a (-h) (neg_ne_zero.mpr hh),
      ordinary_port (a+(-h)*c) (-h) (neg_ne_zero.mpr hh),head,tail,
      ← mul_assoc,step]
  have next : inFreq (p/h) (line a c (-h)) (slot a 0)=(p,p*e) := by
    change (p/h*(0+4-(-h+4)),p/h*(port (0+4) (a+1)-port (0+4) (a+(-h)*c+1))) = _
    rw [head,step,zero_add,exceptional_port,exceptional_port,last,← mul_assoc,step]
  have leg := all (p/h) (div_ne_zero hp hh) (line a c (-h)) (slot a 0)
  rw [first,next] at leg
  exact leg

theorem phase_nz (d : F) : tone d ≠ 0 := by
  intro bad
  have ok := tone_unit d
  rw [bad,zero_mul] at ok
  exact zero_ne_one ok

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
