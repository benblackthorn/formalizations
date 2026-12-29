module

public import Order25GapPairTests
public import Order25SpectrumLocalRephase
import Mathlib.Algebra.Field.ZMod

public section

/- Here key zero is ordinary. The coefficient of k³ precedes that of s³. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
open GapPair renaming run → line

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_add tone_zero tone_inj)
open General (startRay basic)
open SixTables (code)

/-- Form the sparse phase with the coefficient of s²k³ before that of s³k² in the input. -/
@[expose]
def dataOf (z : Params) : PhaseTable := sparse z.1 z.2.2 z.2.1
/-- Reorder the two cubic coefficients of the indexed representative for the triangle test. -/
@[expose]
def slot (n : Fin 6) : Params := ((code n).1,(code n).2.2,(code n).2.1)
/-- The sparse offset table used to compare the different embedding paths. -/
abbrev datum (n : Fin 6) := dataOf (slot n)

theorem toll_read (z : Params) (a c v t : F) :
    General.toll (dataOf z) (line a c v) (line a c t) = (t-v)*Strips.toll z a c v t := by
  simp only [General.toll,dataOf,line,sparse,Strips.toll]
  ring

variable {z : Params} {x : Modes} (all : together (dataOf z) x) {p : F} (hp : p ≠ 0)
include all hp

theorem line_read (a c v t : F) :
    x (line a c v) (p,p*c) =
      tone (-(p*Strips.toll z a c v t)) * x (line a c t) (p,p*c) := by
  by_cases e : t=v
  · subst t
    have self : Strips.toll z a c v v=0 := by simp [Strips.toll]
    rw [self,mul_zero,neg_zero,tone_zero,one_mul]
  have ne := sub_ne_zero.mpr e
  let w := p/(t-v)
  have nonzero : w≠0 := div_ne_zero hp ne
  have step : w*(t-v)=p := div_mul_cancel₀ _ ne
  have labels : multiply w (startRay basic (line a c v) (line a c t)) = (p,p*c) := by
    change (w*(t-v),w*(a+t*c-(a+v*c)))=(p,p*c)
    rw [show a+t*c-(a+v*c)=(t-v)*c by ring,← mul_assoc,step]
  have e₀ := all w nonzero (line a c v) (line a c t)
  rw [labels,toll_read,← mul_assoc,step] at e₀
  exact e₀

theorem triangle_zero (a c j : F) (hc : c ≠ 0)
    (hj₁ : j ≠ 1) (hj₂ : j ≠ 2)
    (hn : x (line a c 1) (p,p*c) ≠ 0) :
    z.1+3*a*z.2.2+(z.2.1+c*z.2.2)*(1+2+j) = 0 := by
  have l₀ := line_read all hp a c 1 2
  have l₁ := line_read all hp a c 2 j
  have l₂ := line_read all hp a c j 1
  let D := ((2:F)-1)*(j-2)*(j-1)
  let T := z.1+3*a*z.2.2+(z.2.1+c*z.2.2)*(1+2+j)
  have sum : -(p*Strips.toll z a c 1 2) + -(p*Strips.toll z a c 2 j) + -(p*Strips.toll z a c j 1) =
      -(p*(c^2*D))*T := by
    calc
      _ = -(p*(Strips.toll z a c 1 2+Strips.toll z a c 2 j+Strips.toll z a c j 1)) := by ring
      _ = _ := by rw [Strips.read_triangle]; unfold D T; ring
  have loop : x (line a c 1) (p,p*c) =
      tone (-(p*(c^2*D))*T) * x (line a c 1) (p,p*c) := by
    calc
      _ = tone (-(p*Strips.toll z a c 1 2))*x (line a c 2) (p,p*c) := l₀
      _ = _ := by
        rw [l₁,l₂,← mul_assoc,← mul_assoc,← tone_add,← tone_add,sum]
  have zero : tone (-(p*(c^2*D))*T) = tone 0 := by
    apply mul_right_cancel₀ hn
    exact loop.symm.trans (by rw [tone_zero,one_mul])
  have nz : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (sub_ne_zero.mpr hj₂)) (sub_ne_zero.mpr hj₁)
  exact (mul_eq_zero.mp (tone_inj zero)).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero hp (mul_ne_zero (pow_ne_zero 2 hc) nz)))

theorem two_tests (a c v : F) (hc : c ≠ 0)
    (hn : x (line a c v) (p,p*c) ≠ 0) :
    z.1+3*a*z.2.2=0 ∧ z.2.1+c*z.2.2=0 := by
  have start : x (line a c 1) (p,p*c) ≠ 0 := by
    intro h
    exact hn ((line_read all hp a c v 1).trans (by rw [h,mul_zero]))
  have t₃ := triangle_zero all hp a c 3 hc (by decide) (by decide) start
  have t₄ := triangle_zero all hp a c 4 hc (by decide) (by decide) start
  have elim : ∀ b d : F, b+d*(1+2+3)=0 → b+d*(1+2+4)=0 → b=0 ∧ d=0 := by decide
  exact elim _ _ t₃ t₄

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
