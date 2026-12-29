module

public import Cyc22PaleyEightSpike
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- In the reverse branch the column intersection is unrestricted.
In the two-centre branch the row intersection is unrestricted. -/
abbrev EightShape (U V : Shore) : Prop :=
  (majority U = 7 ∧ majority V ≤ 6 ∧ doubles V = 0) ∨
  (majority U = 6 ∧ majority V = 5 ∧ doubles V ≤ 1) ∨
  (majority U = 4 ∧ majority V = 7 ∧ doubles U = 0)

theorem eight_shape {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 8 10) :
    U.card = 8 ∧ V.card = 10 ∧
    (c22OrderedFourierMinor q U V).rank < U.card ∧ EightShape U V := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 8 at hu
  change V.card = 10 at hv
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hd,he,_⟩ := split_numbers V
  obtain ⟨ht,h₁,h₂⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  simp only [loss_sites] at hl
  refine ⟨hu,hv,by omega,?_⟩
  by_cases h : bandMinority U ≤ bandMinority V
  · have h' : majority U > majority V := by omega
    unfold EightShape
    omega
  · exact .inr (.inr ⟨by omega,by omega,by omega⟩)

theorem unequal_keys {q : C22ProjectiveRoot} {V : Shore} {X : Keys} {y : F} {A B : Signal}
    (hv : V.card = 10) (hd : majority V = 6) (hr : doubles V = 0) (hx : X.card = 7)
    (v : ChannelsAt q X {y} (keys V 0) (keys V 1) A B) : False := by
  have ht := key_total V
  have hm := key_majority V
  have ha := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp
    ((key_inter V).trans hr))
  by_cases h : (keys V 0).card = 6
  · exact unequal_eight_impossible hx h (by omega) ha v
  · exact unequal_eight_impossible hx (by omega) (by omega) ha.symm v.exchange

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
