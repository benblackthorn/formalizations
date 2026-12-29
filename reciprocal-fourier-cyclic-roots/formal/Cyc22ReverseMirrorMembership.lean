module

public import Cyc22ReverseMirrorSizes

/-! Literal membership and recognition over an arbitrary ordering of the short column pair. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem eight_member {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b m n : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (hn : n ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = rowFour)
    (hC : (keys V u).card = 8) (hD : pulled m n (keys V v) = tips) :
    (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1) ↔
      (pulled m n (keys V u))ᶜ = visible := by
  obtain ⟨hu,hm,hx⟩ := row_sizes hr hb z
  have hd : (keys V v).card = 2 := by
    rw [← pulled_card m _ hn,hD]
    decide
  obtain ⟨hv,hn',hy'⟩ := column_sizes hc hC hd
  have hf : Fits (U,V) := by
    change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
    omega
  rw [← eight_iff (q := q) hr hc hb hn z hy hC hD]
  simp [other,positiveSites,mem_shape,hu,hv,hm]
  exact fun _ => hf

theorem unordered_pair {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = rowFour)
    (hC : (keys V u).card = 8) (hD : (keys V v).card = 2) :
    (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1) ↔
      ∃ m n : F, n ≠ 0 ∧ pulled m n (keys V v) = tips ∧
        (pulled m n (keys V u))ᶜ = visible := by
  constructor
  · intro h
    obtain ⟨m,n,hn,hd⟩ := normalize_pair hD
    exact ⟨m,n,hn,hd,(eight_member hr hc hb hn z hy hC hd).mp h⟩
  rintro ⟨m,n,hn,hd,he⟩
  exact (eight_member hr hc hb hn z hy hC hd).mpr he

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
