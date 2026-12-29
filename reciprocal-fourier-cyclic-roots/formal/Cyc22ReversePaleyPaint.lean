module

public import Cyc22ReversePaleyProduct

/-! A single two-colour paint map, with the heavy tag and all short keys recovered. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror
open TwoDouble TwoDouble.Seed
open scoped Classical

attribute [local instance] primeFact

/-- Assemble the complement and the selected layer in the chosen parity order. -/
abbrev paint (u : Fin 2) (E D : Keys) : Shore := taggedShore u Eᶜ D

theorem paint_layer (u : Fin 2) {c : ℕ} {E D : Keys} (hc : c = 8 ∨ c = 7)
    (he : E.card = 11-c) (hd : D.card = 10-c) (hw : window c E D) :
    Layer c (paint u E D) := by
  have hj := tag_read (colour_ne u) Eᶜ D
  refine ⟨u,otherBit u,colour_ne u,?_,(congrArg Finset.card hj.2).trans hd,?_⟩
  · rw [paint,hj.1,Finset.card_compl,ZMod.card,he]
    omega
  rwa [paint,hj.1,hj.2,compl_compl]

theorem paint_from {u v : Fin 2} {V : Shore} {E D : Keys} (hu : u ≠ v)
    (he : E = (keys V u)ᶜ) (hd : D = keys V v) : paint u E D = V := by
  exact tag_build hu (show Eᶜ = keys V u by rw [he,compl_compl]) hd

theorem paint_order (u : Fin 2) {E D : Keys} (he : E.card ≤ 4) (hd : D.card ≤ 3) :
    (keys (paint u E D) (otherBit u)).card < (keys (paint u E D) u).card := by
  have hj := tag_read (colour_ne u) Eᶜ D
  rw [paint,hj.1,hj.2,Finset.card_compl,ZMod.card]
  omega

theorem paint_read {u i : Fin 2} {E D A B : Keys}
    (he : E.card ≤ 4) (hd : D.card ≤ 3) (ha : A.card ≤ 4) (hb : B.card ≤ 3)
    (h : paint u E D = paint i A B) : u = i ∧ D = B := by
  have hx := paint_order u he hd
  rw [h] at hx
  have hz := heavier_unique (colour_ne u) (colour_ne i) hx (paint_order i ha hb)
  have hy : keys (paint u E D) (otherBit u) = D := (tag_read (colour_ne u) Eᶜ D).2
  rw [h,hz.2] at hy
  exact ⟨hz.1,hy.symm.trans (tag_read (colour_ne i) Aᶜ B).2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
