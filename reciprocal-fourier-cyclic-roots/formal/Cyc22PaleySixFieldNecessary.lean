module

public import Cyc22PaleySixFieldExclude
public import Cyc22PaleySixFieldReverse
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem pair_index {D : Keys} (hd : D.card = 2) :
    ∃ z : F, ∃ i : Fin 5, D = shorter z (fourRay i) := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hd
  let z := 6*(x+y)
  have hz : z+z = x+y := by
    unfold z
    rw [← add_mul,show (6:F)+6=1 by decide,one_mul]
  obtain ⟨i,hi⟩ := four_pair_of hxy hz
  exact ⟨z,i,hi.symm⟩

/-- Five-site and two-site sets sharing a center and a listed radius. -/
abbrev PairOf (C D : Keys) : Prop :=
  ∃ z : F, ∃ i : Fin 5, C = longer z (fourRay i) ∧ D = shorter z (fourRay i)

theorem signed_pair {q : C22ProjectiveRoot} {k l : F} {C D : Keys} {A B : Signal}
    (g : ChannelsAt q (X k l) (Y k l) C D A B)
    (hl : l ≠ 0) (hc : C.card = 5) (hd : D.card = 2) :
    PairOf C D := by
  obtain ⟨z,i,rfl⟩ := pair_index hd
  exact ⟨z,i,reverse_columns g hl (four_ray_ne i) hc,rfl⟩

/-- Necessity only. The short pair and long five-word are read from
the same physical V, in the actual column position or its signed exchange. -/
theorem necessary {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 6 7) :
    (∃ k l : F, l ≠ 0 ∧ keys U 0 = X k l ∧ keys U 1 = Y k l) ∧
      (PairOf (keys V 0) (keys V 1) ∨ PairOf (keys V 1) (keys V 0)) := by
  obtain ⟨hu,hv,hr,hs⟩ := alternatives hp
  rcases hs with ⟨ha,hc,hd⟩|⟨ha,hc,hd⟩
  · exact False.elim (exclude_first hu hv hr ha hc hd)
  have ht := key_total U
  have hx := key_majority U
  obtain ⟨k,l,hl,he,ho⟩ := cubic_chart (P := keys U 0) (N := keys U 1)
    (by omega) (by omega) (reverse_face hu hv ha hd hc hr)
  refine ⟨⟨k,l,hl,he,ho⟩,?_⟩
  obtain ⟨A,B,g⟩ := physical_channels (q := q) (U := U) (V := V) (by omega)
  rw [he,ho] at g
  have hz := key_total V
  have hm := key_majority V
  by_cases h : (keys V 0).card = 5
  · exact .inl (signed_pair g hl h (by omega))
  · exact .inr (signed_pair g.exchange hl (by omega) (by omega))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
