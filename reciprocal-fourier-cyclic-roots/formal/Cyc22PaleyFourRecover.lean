module

public import Cyc22PaleyFourCentres
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Ordered pair of distinct indices among the five radial offsets. -/
abbrev FourOffsets := {p : Fin 5 × Fin 5 // p.1 ≠ p.2}

theorem four_pairs_of {C D : Keys} (hp : Disjoint C D)
    {h x u v : F} (hc : C = {h,x}) (hd : D = {u,v})
    (hx : h ≠ x) (hv : u ≠ v) (he : h+x = u+v) :
    ∃ z : F, ∃ p : FourOffsets, fourWings z p.val.1 = C ∧ fourWings z p.val.2 = D := by
  let z := 6*(h+x)
  have hz : z+z = h+x := by
    unfold z
    rw [← add_mul,show (6 : F)+6=1 by decide,one_mul]
  obtain ⟨i,hi⟩ := four_pair_of hx hz
  obtain ⟨j,hj⟩ := four_pair_of hv (hz.trans he)
  have hn : i ≠ j := by
    intro e
    subst j
    have h₀ : h ∈ C := by rw [hc]; simp
    have hs : C = D := hc.trans (hi.symm.trans (hj.trans hd.symm))
    exact Finset.disjoint_left.mp hp h₀ (hs ▸ h₀)
  exact ⟨z,⟨(i,j),hn⟩,hi.trans hc.symm,hj.trans hd.symm⟩

theorem four_recover {q : C22ProjectiveRoot} {X C D : Keys} {w : F} {A B : Signal}
    (g : ChannelsAt q X {w} C D A B) (ht : X.card = 3)
    (hc : C.card = 2) (hd : D.card = 2) (hp : Disjoint C D) :
    (∃ r, fourTriple w r = X) ∧
    (∃ z : F, ∃ p : FourOffsets, fourWings z p.val.1 = C ∧ fourWings z p.val.2 = D) := by
  obtain ⟨t,i,j,hi,hj,hij,rfl⟩ := reverse_three ht
  obtain ⟨h,x,hhx,ec⟩ := Finset.card_eq_two.mp hc
  obtain ⟨u,v,huv,ed⟩ := Finset.card_eq_two.mp hd
  have hh : h ∈ C := by rw [ec]; simp
  have hx : x ∈ C := by rw [ec]; simp
  have hu : u ∈ D := by rw [ed]; simp
  have hv : v ∈ D := by rw [ed]; simp
  have sep {a b : F} (ha : a ∈ C) (hb : b ∈ D) : a ≠ b :=
    fun e => Finset.disjoint_left.mp hp ha (e.symm ▸ hb)
  have hs := five_site_axes hhx (sep hh hu) (sep hh hv) (sep hx hu) (sep hx hv) huv
  have hk : 3 ≤ (C ∪ D).card := by rw [Finset.card_union_of_disjoint hp,hc,hd]; decide
  obtain ⟨he,hm,hw⟩ := four_link g hi hj hij hh hx hu hv hs hk
  exact ⟨four_triple_of hi hj hij hm hw,four_pairs_of hp ec ed hhx huv he⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
