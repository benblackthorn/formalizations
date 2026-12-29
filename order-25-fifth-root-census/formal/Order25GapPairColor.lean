module

public import Order25GapPairPure
public import Order25GapPairTurn
import Mathlib.Algebra.Field.ZMod

public section

/- Normalized slope r/p on the mixed subsystem. The color is the
   intercept at k=4, with two square classes only above a=1. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Flat
open GapPair.Reset renaming twist → cube

open LegendrePairs.Order25.Lines (tone_zero)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

export LegendrePairs.Order25.FifthCensus.GapPair.Reset (Away)
/-- Component labels distinguish four ordinary intercepts and two classes at intercept one. -/
abbrev Color := Away ⊕ Bool
/-- A nonzero first frequency and a component label index the extra joint directions. -/
abbrev Extra := NZ × Color

/-- Test whether the square of the derivative is one. -/
@[expose]
def bit (e : F) : Bool := if e^2=1 then true else false

/-- Split intercept one by the square of the derivative and leave the other intercepts intact. -/
@[expose]
def paint (a c : F) : Color :=
  if e : a=1 then .inr (bit c) else .inl ⟨a,e⟩

/-- Label a line by its row at fibre 4, with a further split at row one. -/
@[expose]
def pigment (s k c : F) : Color := paint (s+(4-k)*c) c

/-- Pair the first frequency with the component of the line through (s,k) of slope r/p. -/
@[expose]
def tag (s k : F) (p r : NZ) : Extra := (p,pigment s k (r.val/p.val))

/-- Subtract the exceptional values at a and a − hc in that order, then divide by h. -/
@[expose]
def chord (a c h : F) : F := (port 4 a - port 4 (a-h*c))/h

theorem chord_nz (a c h : F) (hc : c ≠ 0) (hh : h ≠ 0) : chord a c h ≠ 0 := by
  have ne : a ≠ a-h*c := by
    intro e
    have bad : h*c = 0 := by
      calc
        _ = a-(a-h*c) := by ring
        _ = 0 := sub_eq_zero.mpr e
    exact mul_ne_zero hh hc bad
  exact div_ne_zero (sub_ne_zero.mpr (port_ne 4 ne)) hh

theorem central_chord (c h : F) (hh : h ≠ 0) : chord 1 c h = h^2*c^3 := by
  unfold chord
  apply (div_eq_iff hh).mpr
  rw [cube,cube]
  ring

theorem chord_paint (a c h : F) (hh : h ≠ 0) :
    paint a (chord a c h) = paint a c := by
  by_cases e : a=1
  · subst a
    rw [central_chord c h hh]
    have same : (h^2*c^3)^2 = c^2 := by
      have fourth := (show ∀ t : F, t ≠ 0 → t^4 = 1 by decide) h hh
      have sixth := (show ∀ t : F, t^6 = t^2 by decide) c
      calc
        _ = h^4*c^6 := by ring
        _ = _ := by rw [fourth,sixth,one_mul]
    simp only [paint,dite_eq_left rfl,bit,same]; rfl
  · simp [paint,e]

theorem arrive (s k t : F) (hk : k ≠ 4) :
    pigment s k ((t-s)/(4-k)) =
      pigment t 4 ((port 4 t-port 4 s)/(4-k)) := by
  let c := (t-s)/(4-k)
  have nz := sub_ne_zero.mpr (Ne.symm hk)
  have step : (4-k)*c = t-s := (mul_comm _ _).trans (div_mul_cancel₀ _ nz)
  have hold : s+(4-k)*c=t := by rw [step]; ring
  have back : t-(4-k)*c=s := by rw [step]; ring
  have e : chord t c (4-k) = (port 4 t-port 4 s)/(4-k) := by unfold chord; rw [back]
  change paint (s+(4-k)*c) c = paint (t+(4-4)*((port 4 t-port 4 s)/(4-k)))
    ((port 4 t-port 4 s)/(4-k))
  rw [hold,sub_self,zero_mul,add_zero,← e,chord_paint t c (4-k) nz]

theorem fork (s k t l : F) (ne : l ≠ k) :
    pigment s k ((port k t-port k s)/(l-k)) =
      pigment t l ((port l t-port l s)/(l-k)) := by
  have nz := sub_ne_zero.mpr ne
  have ordinary (z y : F) (hz : z ≠ 4) : port z y = y := by simp [port,hz]
  by_cases hk : k=4
  · subst k
    have rev (v w : F) : (v-w)/(l-4) = (w-v)/(4-l) := by
      apply (div_eq_iff nz).mpr
      have d := div_mul_cancel₀ (w-v) (sub_ne_zero.mpr (Ne.symm ne))
      calc
        _ = -(w-v) := by ring
        _ = -((w-v)/(4-l)*(4-l)) := by rw [d]
        _ = _ := by ring
    rw [ordinary l t ne,ordinary l s ne,rev,rev t s]
    exact (arrive t l s ne).symm
  · rw [ordinary k t hk,ordinary k s hk]
    by_cases hl : l=4
    · subst l
      exact arrive s k t hk
    · rw [ordinary l t hl,ordinary l s hl]
      let c := (t-s)/(l-k)
      have step : (l-k)*c = t-s := (mul_comm _ _).trans (div_mul_cancel₀ _ nz)
      have same : s+(4-k)*c = t+(4-l)*c := by
        calc
          _ = s+(l-k)*c+(4-l)*c := by ring
          _ = _ := by rw [step]; ring
      exact congrArg (fun a => paint a c) same

theorem tag_edge (u : F) (hu : u ≠ 0) (s k t l : F) (hs : t ≠ s) (hk : l ≠ k) :
    tag s k (hop u hu hk) (hop u hu (port_ne k hs)) =
      tag t l (hop u hu hk) (hop u hu (port_ne l hs)) := by
  have cancel (v : F) : u*v/(u*(l-k)) = v/(l-k) := by
    have nz := sub_ne_zero.mpr hk
    apply (div_eq_iff (mul_ne_zero hu nz)).mpr
    calc
      _ = u*(v/(l-k)*(l-k)) := by rw [div_mul_cancel₀ _ nz]
      _ = _ := by ring
  apply Prod.ext
  · rfl
  · change pigment s k (u*(port k t-port k s)/(u*(l-k))) =
      pigment t l (u*(port l t-port l s)/(u*(l-k)))
    rw [cancel,cancel]
    exact fork s k t l hk

/-- Extend one value per component to a function on all mixed sites. -/
@[expose]
def spread (v : Extra → ℂ) : Mixed := fun s k p r => v (tag s k p r)

theorem insert_flat (f : Pure → ℂ) (v : Extra → ℂ) :
    assemble f (spread v) ∈ allClocks false := by
  apply (every_edges false _).mpr
  intro u hu
  apply (assembly_edges false u hu f _).mpr
  intro s k t l hs hk
  rw [show tilt false = 0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero,one_mul]
  exact congrArg v (tag_edge u hu s k t l hs hk)

end LegendrePairs.Order25.FifthCensus.GapPair.Flat
end
