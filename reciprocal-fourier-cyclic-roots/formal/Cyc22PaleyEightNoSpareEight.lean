module

public import Cyc22PaleyEightNoSpareSystem

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {R T E X Y C D : Keys} {A B S : Signal}

/-- Eight selected keys, each prescribing either a plus zero or a
minus zero on two disjoint shores, are impossible. -/
theorem eight_impossible (hr : R.card = 8) (ht : T.card = 8)
    (ha : Within E A) (he : ∀ u ∈ E, S u = A u) (hs : Within R S) (h : S ≠ 0)
    (w : ∀ t ∈ T, ft q S t = 0 ∨ ft q S t = 2*ft q A t) : False := by
  have hv : (fun t : T => ft q S t) ≠ 0 := by
    intro hz
    apply h
    refine prime_cut (q := q) (C := T) hs ?_ (by rw [hr,ht])
    intro t ht'
    exact congrFun hz (⟨t,ht'⟩ : T)
  have hu₀ : (Rᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hr]
  have hz₀ : (Tᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨y,hy,ey⟩ := pack_three hu₀
  obtain ⟨z,hz,ez⟩ := pack_three hz₀
  have v : ∀ i, S (y i) = 0 := by
    intro i
    have hu := in_sites y i
    rw [ey] at hu
    exact Classical.byContradiction fun e => Finset.mem_compl.mp hu (hs (y i) e)
  have k := (eight_missing q hz ez v).all ez
  exact odd_eight (negative_clean hy) hz.1 hz.2.1 hz.2.2
    (system ht (integral_minor _ _ _ _ _) ha he k w hv)

theorem disjoint_layer_bound (w : ChannelsAt q X Y C D A B) (hxy : Disjoint X Y)
    (hr : (X ∪ Y).card = 8) : (C ∪ D).card ≤ 7 := by
  by_contra h
  obtain ⟨T,ht,hu⟩ := Finset.exists_subset_card_eq (by omega : 8 ≤ (C ∪ D).card)
  obtain ⟨hs,ha,_,hx⟩ := plus_row w hxy
  refine eight_impossible (q := q) hr hu w.left ha hs hx ?_
  intro t hm
  rcases Finset.mem_union.mp (ht hm) with h₁ | h₁
  · exact Or.inl (w.plus t h₁)
  right
  have e := w.minus t h₁
  rw [ft_sub,Pi.sub_apply] at e
  rw [ft_add,Pi.add_apply,sub_eq_zero.mp e,two_mul]

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
