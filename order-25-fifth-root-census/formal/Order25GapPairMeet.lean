module

public import Order25GapPairColor
import Mathlib.Algebra.Field.ZMod

public section

/- Direct paths from ordinary keys to the exceptional fiber and
   between its normalized nonzero slope readings. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Flat
open GapPair.Reset renaming twist → cube

open LegendrePairs.Order25.Lines (tone_zero)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Evaluate a mode on the line of slope c that meets fibre 4 at row a. -/
@[expose]
def ordinary (x : Modes) (p a c k : F) : ℂ := x (a-(4-k)*c,k) (p,p*c)
/-- Sample at row a of the exceptional fibre with frequencies p and pe. -/
@[expose]
def tip (x : Modes) (p a e : F) : ℂ := x (a,4) (p,p*e)

variable {x : Modes} (h : x ∈ allClocks false) {p : F} (hp : p ≠ 0)
include h hp

theorem segment (s k t l : F) (ne : l ≠ k) :
    x (s,k) (p,p*((port k t-port k s)/(l-k))) =
    x (t,l) (p,p*((port l t-port l s)/(l-k))) := by
  have nz := sub_ne_zero.mpr ne
  let u := p/(l-k)
  have hu : u ≠ 0 := div_ne_zero hp nz
  have sec (v : F) : u*v = p*(v/(l-k)) := by
    unfold u
    simp only [div_eq_mul_inv]
    ring
  have e := (every_edges false x).mp h u hu (s,k) (t,l)
  have key : u*(l-k)=p := div_mul_cancel₀ _ nz
  simp only [outFreq,inFreq,show tilt false=0 by rfl,mul_zero,zero_mul,neg_zero,
    tone_zero,one_mul,key] at e
  rw [sec (port k t-port k s),sec (port l t-port l s)] at e
  exact e

theorem along (a c k l : F) (hk : k ≠ 4) (hl : l ≠ 4) :
    ordinary x p a c k = ordinary x p a c l := by
  by_cases ne : l=k
  · rw [ne]
  have leg := segment h hp (a-(4-k)*c) k (a-(4-l)*c) l ne
  have same : (a-(4-l)*c-(a-(4-k)*c))/(l-k) = c := by
    apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
    ring
  simp only [port,ite_eq_right hk,ite_eq_right hl,same] at leg
  exact leg

theorem meet_tip (a c d : F) (hd : d ≠ 0) :
    ordinary x p a c 0 = tip x p a (chord a c d) := by
  have away : 4-d ≠ 4 := by
    intro bad
    have z : d = 0 := by
      calc
        _ = 4-(4-d) := by ring
        _ = 0 := sub_eq_zero.mpr bad.symm
    exact hd z
  have leg := segment h hp (a-d*c) (4-d) a 4 (Ne.symm away)
  have base (s : F) : port (4-d) s = s := by simp [port,away]
  have same : (a-(a-d*c))/d = c := by
    apply (div_eq_iff hd).mpr
    ring
  have step : 4-(4-d)=d := by ring
  rw [base,base,step,same] at leg
  refine (along h hp a c 0 (4-d) (by decide) away).trans ?_
  unfold ordinary
  rw [step]
  exact leg

theorem central_flip (e : F) : tip x p 1 e = tip x p 1 (-e) := by
  have m := (meet_tip h hp 1 (e^3) 1 one_ne_zero).symm.trans
    (meet_tip h hp 1 (e^3) 2 (by decide))
  have ninth : (e^3)^3 = e := (show ∀ y : F, (y^3)^3 = y by decide) e
  rw [central_chord _ _ one_ne_zero,central_chord _ 2 (by decide),ninth,
    one_pow,one_mul,show (2:F)^2 = -1 by decide,neg_one_mul] at m
  exact m

theorem away_double (a e : F) (ha : a ≠ 1) (he : e ≠ 0) :
    tip x p a e = tip x p a (2*e) := by
  let c := e/(a-1)^2
  let d := (a-1)/c
  have nz := sub_ne_zero.mpr ha
  have sq := pow_ne_zero 2 nz
  have hc : c ≠ 0 := div_ne_zero he sq
  have hd : d ≠ 0 := div_ne_zero nz hc
  have hneg : -d ≠ 0 := neg_ne_zero.mpr hd
  have coef : (a-1)^2*c = e := (mul_comm _ _).trans (div_mul_cancel₀ _ sq)
  have step : d*c = a-1 := div_mul_cancel₀ _ hc
  have product : e*d = (a-1)^3 := by
    calc
      _ = (a-1)^2*c*d := congrArg (fun y => y*d) coef.symm
      _ = (a-1)^2*(d*c) := by ring
      _ = _ := by rw [step]; ring
  have fwd : chord a c d = e := by
    unfold chord
    apply (div_eq_iff hd).mpr
    rw [cube,cube,step,product]
    ring
  have rev : chord a c (-d) = 2*e := by
    unfold chord
    apply (div_eq_iff hneg).mpr
    rw [cube,cube,neg_mul,step]
    calc
      _ = (-(2:F)-5)*(a-1)^3 := by ring
      _ = -(2:F)*(e*d) := by rw [product,show (5:F)=0 by decide,sub_zero]
      _ = _ := by ring
  have m := (meet_tip h hp a c d hd).symm.trans (meet_tip h hp a c (-d) hneg)
  rw [fwd,rev] at m
  exact m

end LegendrePairs.Order25.FifthCensus.GapPair.Flat
end
