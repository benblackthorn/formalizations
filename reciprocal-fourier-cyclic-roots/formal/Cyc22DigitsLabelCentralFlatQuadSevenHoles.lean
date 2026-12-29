module

import Cyc22RestCoordinates
public import Cyc22DigitsLabelCentralFlatQuadSevenKnown

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming two_points → pair_keys

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {q : C22ProjectiveRoot} {A B : Signal} {T E D J : Keys} {x : F}

/-- Reorder the exponent exactly as required for the two missing keys. -/
theorem synthesis_at (q : C22ProjectiveRoot) (A : Signal) (t : F) (c : ℂ) :
    (∑ r : F, (c * ft q A r) * capWave q ((-t)*r)) = c * (11 * A t) := by
  rw [← synth_ft q A t,synth,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [show (-t)*r= -(r*t) by ring,mul_assoc]

theorem hole_pair (he : E.card = 3) (hr : (J \ D).card = 2)
    (w : ChannelsAt q Tᶜ E Dᶜ J A B) (hx : x ∈ E)
    {i j : F} (hij : i ≠ j) (hp : D \ J = {i,j}) {t : F} (ht : t ∈ T \ E) :
    Band q (2 * B x)
      ((11 * ft q (A+B) i) * capWave q ((-t)*i) +
       (11 * ft q (A+B) j) * capWave q ((-t)*j)) := by
  obtain ⟨htT,htE⟩ := Finset.mem_sdiff.mp ht
  have htA : A t = 0 := not_ne_iff.mp fun h => Finset.mem_compl.mp (w.left t h) htT
  have htB : B t = 0 := not_ne_iff.mp fun h => htE (w.right t h)
  let f : F → ℂ := fun r => (11 * ft q (A+B) r) * capWave q ((-t)*r)
  have hz : (∑ r : F, f r) = 0 := by
    dsimp only [f]
    rw [synthesis_at,Pi.add_apply,htA,htB,add_zero,mul_zero,mul_zero]
  have hh : Band q (2 * B x) (∑ r ∈ (D \ J)ᶜ, f r) := by
    apply Band.sum
    intro r h
    exact (off_holes he hr w hx (Finset.mem_compl.mp h)).scale (Whole.wave _ _)
  have hc : Band q (2 * B x) (∑ r ∈ D \ J, f r) := by
    have hz' := Finset.sum_add_sum_compl (D \ J) f
    rw [hz] at hz'
    have e := congrArg (fun z => z - ∑ r ∈ (D \ J)ᶜ, f r) hz'
    simp only [add_sub_cancel_right,zero_sub] at e
    rw [e]
    exact hh.neg
  rw [hp,Finset.sum_insert (by simpa using hij : i ∉ ({j} : Keys)),Finset.sum_singleton] at hc
  exact hc

/-- Two distinct zero positions outside the minority keys recover
the two omitted frequencies, at one more factor eleven. -/
theorem all_bands (he : E.card = 3) (hd : D.card = 5) (hj : J.card = 5)
    (hr : (J \ D).card = 2) (hg : 2 ≤ (T \ E).card)
    (w : ChannelsAt q Tᶜ E Dᶜ J A B) (hx : x ∈ E) (v : F) :
    Band q (2 * B x) (11 * (11 * ft q (A+B) v)) := by
  by_cases hv : v ∈ D \ J
  · obtain ⟨i,j,hij,hp⟩ := pair_keys (hole_size hd hj hr)
    obtain ⟨r,s,hrm,hsm,hrs⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (T \ E).card)
    have hn : -r ≠ -s := fun h => hrs (neg_inj.mp h)
    obtain ⟨hi,hj'⟩ := two_axes hn hij (hole_pair he hr w hx hij hp hrm)
      (hole_pair he hr w hx hij hp hsm)
    rw [hp,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hi
    exact hj'
  exact (off_holes he hr w hx hv).eleven

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
