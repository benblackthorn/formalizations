module

public import Cyc22ReversePaleyPairs

/-! Same-q equivalence with precisely two disjoint pairs of repeated words. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem Paired.size {E D : Keys} (h : Paired E D) : E.card = 4 := by
  obtain ⟨x,y,z,u,hxy,hzu,hg,rfl,_,_⟩ := h
  rw [Finset.card_union_of_disjoint hg]
  simp [hxy,hzu]

theorem Paired.signed {E D : Keys} (h : Paired E D) (q : C22ProjectiveRoot) {k : F}
    (hk : k ≠ 0) : ∃ w : Signal, SignedWord q k E D w := by
  obtain ⟨x,y,z,u,hxy,hzu,hg,he,hi,hj⟩ := h
  have hz := Finset.disjoint_left.mp hg (show x ∈ ({x,y} : Keys) by simp)
  have hxz : x ≠ z := fun ht => hz (by rw [ht]; simp)
  have hxu : x ≠ u := fun ht => hz (by rw [ht]; simp)
  exact two_pairs q hk (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he])
    hxy hxz hxu hzu hi hj

theorem paired_signed {q : C22ProjectiveRoot} {k : F} {E D : Keys}
    (hk : k ≠ 0) (he : E.card = 4) (hd : D.card = 3) :
    (∃ w : Signal, SignedWord q k E D w) ↔ Paired E D := by
  constructor
  · rintro ⟨w,h⟩
    exact (h.four hk he).paired he hd
  exact fun h => h.signed q hk

theorem seven_iff {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = short)
    (he : ((keys V u)ᶜ).card = 4) (hd : (keys V v).card = 3) :
    0 < loss q (sites (U,V)) ↔ Paired (keys V u)ᶜ (keys V v) :=
  (word_test hr hc hb z hy).trans (paired_signed hb he hd)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
