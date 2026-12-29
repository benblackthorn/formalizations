module

public import Cyc22PaleySevenFiveColours
public import Cyc22PaleySevenRemaining

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

variable {P N : Keys} {U V : Shore} {q : C22ProjectiveRoot}

/-- Disjoint layer classification without a normalized-color scan. -/
theorem disjoint_chart (hp : P.card = 4) (hn : N.card = 4) (hd : Disjoint P N)
    (h : SixField.Fault 5 2 P N) :
    ∃ z l : F, l ≠ 0 ∧ P = red false z l ∧ N = blue false z l := by
  obtain ⟨h⟩ := contact hp hn h
  obtain ⟨z,a,b,c,d,e,hh⟩ := centered h
  obtain ⟨w,u,v,hg⟩ := full_product hp hn hd hh
  have hm := balanced_coeffs (sweep_zero hg)
  obtain ⟨l,hl,ha,hb,hc⟩ := hm.scale
  refine ⟨z,l,hl,?_,?_⟩
  · apply identify_red hp
    simpa only [ha,hb,hc] using hh.plus
  apply identify_red hn
  intro x hx
  have h₀ := hh.minus x hx
  rw [hm.sign,hm.same,ha,hb,hc] at h₀
  linear_combination h₀

/-- Ordered positive masks with row majority five have balanced
column layers and the actual Pascal pair in that order. -/
def Input (q : C22ProjectiveRoot) (U V : Shore) : Prop :=
  (U,V) ∈ positiveSites q 7 8 ∧
  majority U = 5 ∧
  U.card = 7 ∧
  (keys V 0).card = 4 ∧
  (keys V 1).card = 4 ∧
  (keys V 0 ∩ keys V 1).card ≤ 1 ∧
  SixField.Fault 5 2 (keys V 0) (keys V 1)

theorem Input.positive (f : Input q U V) : (U,V) ∈ positiveSites q 7 8 :=
  f.1

theorem Input.majorityFive (f : Input q U V) : majority U = 5 :=
  f.2.1

theorem Input.rowSize (f : Input q U V) : U.card = 7 :=
  f.2.2.1

theorem Input.evenSize (f : Input q U V) : (keys V 0).card = 4 :=
  f.2.2.2.1

theorem Input.oddSize (f : Input q U V) : (keys V 1).card = 4 :=
  f.2.2.2.2.1

theorem Input.overlap (f : Input q U V) : (keys V 0 ∩ keys V 1).card ≤ 1 :=
  f.2.2.2.2.2.1

theorem Input.fault (f : Input q U V) : SixField.Fault 5 2 (keys V 0) (keys V 1) :=
  f.2.2.2.2.2.2

theorem enter (p : (U,V) ∈ positiveSites q 7 8) (h : majority U = 5) : Input q U V := by
  have hs := mem_shape.mp (Finset.mem_filter.mp p).1
  change U.card = 7 ∧ V.card = 8 at hs
  have hv : majority V = 4 ∧ doubles V ≤ 1 := by
    rcases shapes p with hp | hp | hp
    · have := hp.1
      omega
    · exact hp.2
    have := hp.1
    omega
  have ur := hs.1
  have vr := hs.2
  have hv₁ := hv.1
  have hv₂ := hv.2
  have ht := key_total V
  have hm := key_majority V
  rw [hv₁] at hm
  rw [vr] at ht
  have he := key_sizes V
  refine ⟨p,h,ur,by omega,by omega,by rw [key_inter]; exact hv₂,?_⟩
  exact SixField.actual_fault (q := q) (U := U) (V := V)
    (by omega) h.symm (by decide) (by omega) (by rw [ordered_rank p,hs.1]; decide)

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
