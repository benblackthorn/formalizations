module

public import Cyc22ReversePaleyPaint

/-! The directed three-key chart selects exactly one actual 7+3 column. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

/-- Tagged column obtained from four marks and three selected positions. -/
abbrev threeColumn (p : Directed) : Shore :=
  paint p.1 (marks p.2.1 p.2.2) (tri p.2.1 p.2.2)

theorem three_onto (V : Shore) :
    Layer 7 V ↔ ∃ p ∈ directed, threeColumn p = V := by
  have hn : (7:ℕ) ≠ 8 := by decide
  constructor
  · rintro ⟨u,v,hu,_,hd,hw⟩
    have hd' : (keys V v).card = 3 := hd
    rw [window,ite_eq_right hn,paired_chart hd'] at hw
    obtain ⟨r,d,h0,hD,hE⟩ := hw
    exact ⟨(u,r,d),(in_directed _).mpr h0,paint_from hu hE.symm hD.symm⟩
  rintro ⟨p,hp,rfl⟩
  have hd := (in_directed p).mp hp
  have hw := actual_pairs p.2.1 hd
  exact paint_layer p.1 (Or.inr rfl) hw.size (tri_size _ hd)
    (by rw [window,ite_eq_right hn]; exact hw)

theorem three_inj {p r : Directed} (hp : p ∈ directed) (hr : r ∈ directed)
    (h : threeColumn p = threeColumn r) : p = r := by
  have ha := (in_directed p).mp hp
  have hb := (in_directed r).mp hr
  have hx := (actual_pairs p.2.1 ha).size
  have hy := (actual_pairs r.2.1 hb).size
  have h1 := tri_size p.2.1 ha
  have h2 := tri_size r.2.1 hb
  have he := paint_read (u := p.1) (i := r.1)
    (E := marks p.2.1 p.2.2) (A := marks r.2.1 r.2.2)
    (D := tri p.2.1 p.2.2) (B := tri r.2.1 r.2.2)
    (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨hr',hd'⟩ := tri_unique ha hb he.2
  exact Prod.ext he.1 (Prod.ext hr' hd')

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
