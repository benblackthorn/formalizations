module

public import Cyc22ReverseMirrorParameters
public import Cyc22ReversePaleyPaint

/-! An unordered pair of short keys selects exactly one actual 8+2 column. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

theorem choices_iff (p : Part) : p ∈ choices ↔ p.2.card = 2 := by
  simp [choices,pairs,Finset.mem_powersetCard]

/-- Chosen trine for a two-element set of shifts. -/
@[expose] noncomputable def trineFor (D : Keys) : Keys :=
  if h : D.card = 2 then Classical.choose (trine_exists h).exists else ∅

theorem trine_for {D : Keys} (hd : D.card = 2) : Trine (trineFor D) D := by
  rw [trineFor,dite_eq_left hd]
  exact Classical.choose_spec (trine_exists hd).exists

/-- Column painted by the trine associated with a pair. -/
noncomputable abbrev twoColumn (p : Part) : Shore :=
  paint p.1 (trineFor p.2) p.2

theorem two_onto (V : Shore) :
    Layer 8 V ↔ ∃ p ∈ choices, twoColumn p = V := by
  constructor
  · rintro ⟨u,v,hu,_,hd,hw⟩
    have hd' : (keys V v).card = 2 := hd
    have ht : Trine (keys V u)ᶜ (keys V v) := by
      simpa only [window,ite_true] using hw
    have he := (trine_exists hd').unique (trine_for hd') ht
    exact ⟨(u,keys V v),(choices_iff _).mpr hd',paint_from hu he rfl⟩
  rintro ⟨p,hp,rfl⟩
  have hd := (choices_iff p).mp hp
  have ht := trine_for hd
  exact paint_layer p.1 (Or.inl rfl) ht.1 hd (by rw [window,ite_eq_left rfl]; exact ht)

theorem two_inj {p r : Part} (hp : p ∈ choices) (hr : r ∈ choices)
    (h : twoColumn p = twoColumn r) : p = r := by
  have ha := (choices_iff p).mp hp
  have hb := (choices_iff r).mp hr
  have hx := (trine_for ha).1
  have hy := (trine_for hb).1
  have he := paint_read (u := p.1) (i := r.1) (E := trineFor p.2) (A := trineFor r.2)
    (D := p.2) (B := r.2) (by omega) (by omega) (by omega) (by omega) h
  exact Prod.ext he.1 he.2

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
