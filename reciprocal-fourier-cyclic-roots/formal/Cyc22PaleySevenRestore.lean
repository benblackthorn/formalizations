module

public import Cyc22PaleySevenRead
public import Cyc22PaleySignedProbe
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

theorem restore_six {q : C22ProjectiveRoot} {X C D : Keys} {y h : F}
    {c : Bool} {A B : Signal} (v : ChannelsAt q X {y} C D A B)
    (hp : C ⊆ unshift h (colour c)) (hn : D ⊆ unshift h (colour (!c)))
    (hs : C.card + D.card = 8) (hx : X.card = 6) :
    ∃ e, X = majorKeys y e := by
  obtain ⟨hu,a,b,g⟩ := recover_gaps hp hn hs
  have hb : B y ≠ 0 := one_minor_ne v (by rw [hx,Finset.card_singleton,hu]; decide)
  obtain ⟨K,L,M,T,ht⟩ := read_omissions v hp hn g hb
  obtain ⟨e,he⟩ := ht.rigid (by rw [reflect_card,key_compl,hx])
  refine ⟨e,?_⟩
  rw [majorKeys,← he,reflect_twice,compl_compl]

/-- Conditional only on the actual two-column erasure projection. No
row parent, lifted solution, sign symmetry or candidate tally is given. -/
theorem lift_projected {q : C22ProjectiveRoot} {U V : Shore} {v : ColParam}
    (p : (U,V) ∈ positiveSites q 7 8) (hm : majority U = 6)
    (hv : V ⊆ colCode v) : ∃ r, rowCode r = U := by
  obtain ⟨hu,hw⟩ : U.card = 7 ∧ V.card = 8 :=
    mem_shape.mp (Finset.mem_filter.mp p).1
  have he := subkeys hv 0
  have ho := subkeys hv 1
  simp only [colCode,pack_even,pack_odd] at he ho
  have hs := (key_total V).trans hw
  have ht := key_total U
  have h₀ := key_majority U
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by
    rw [ordered_rank p,hu]
    decide
  obtain ⟨A,B,w⟩ := physical_channels hr
  by_cases h : (keys U 0).card = 6
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (keys U 1).card = 1 by omega)
    rw [hy] at w
    obtain ⟨e,hx⟩ := restore_six w he ho hs h
    refine ⟨(y,e,false),?_⟩
    change pack (majorKeys y e) {y} = U
    rw [← hx,← hy,pack_keys]
  · have hc : (keys U 1).card = 6 := by omega
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (keys U 0).card = 1 by omega)
    rw [hy] at w
    obtain ⟨e,hx⟩ := restore_six w.swap he ho hs hc
    refine ⟨(y,e,true),?_⟩
    change pack {y} (majorKeys y e) = U
    rw [← hx,← hy,pack_keys]

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
