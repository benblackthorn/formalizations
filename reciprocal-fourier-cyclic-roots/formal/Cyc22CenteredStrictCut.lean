module

public import Cyc22CapChannels
public import Cyc22SquareKeys
import Cyc22CapPhysical

/-! A strict physical prime cut in both orientations, retaining the row overlap. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

private theorem not_both {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (h : ChannelsAt q X Y C D A B) (hp : A + B = 0) (hm : A - B = 0) : False := by
  have e : A = B := sub_eq_zero.mp hm
  rw [e] at hp
  have hb : B = 0 := by
    funext i
    have z : B i + B i = 0 := congrFun hp i
    rw [← two_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  exact h.nontrivial ⟨e.trans hb, hb⟩

theorem plus_live {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (h : ChannelsAt q X Y C D A B) (hd : (X ∩ Y).card ≤ D.card) : A + B ≠ 0 := by
  intro hp
  apply not_both h hp
  refine prime_cut ?_ h.minus hd
  intro i hi
  have e : A i + B i = 0 := congrFun hp i
  refine Finset.mem_inter.mpr ⟨h.left i ?_, h.right i ?_⟩
  · intro ha
    rw [ha, zero_add] at e
    exact hi (by rw [Pi.sub_apply, ha, e, sub_self])
  · intro hb
    rw [hb, add_zero] at e
    exact hi (by rw [Pi.sub_apply, hb, e, sub_self])

theorem minus_live {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (h : ChannelsAt q X Y C D A B) (hc : (X ∩ Y).card ≤ C.card) : A - B ≠ 0 := by
  intro hm
  refine not_both h (prime_cut ?_ h.plus hc) hm
  intro i hi
  have e := congrFun (sub_eq_zero.mp hm) i
  refine Finset.mem_inter.mpr ⟨h.left i ?_, h.right i ?_⟩
  · intro ha
    exact hi (by rw [Pi.add_apply, ← e, ha, add_zero])
  · intro hb
    exact hi (by rw [Pi.add_apply, e, hb, add_zero])

theorem strict_cuts {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (h : ChannelsAt q X Y C D A B) (hc : (X ∩ Y).card ≤ C.card)
    (hd : (X ∩ Y).card ≤ D.card) :
    C.card < (X ∪ Y).card ∧ D.card < (X ∪ Y).card := by
  constructor
  · apply lt_of_not_ge
    intro he
    refine plus_live h hd (prime_cut ?_ h.plus he)
    intro i hi
    apply Finset.mem_union.mpr
    by_cases ha : A i = 0
    · right
      exact h.right i (fun hb => hi (by rw [Pi.add_apply, ha, hb, add_zero]))
    · exact Or.inl (h.left i ha)
  · apply lt_of_not_ge
    intro he
    refine minus_live h hc (prime_cut ?_ h.minus he)
    intro i hi
    apply Finset.mem_union.mpr
    by_cases ha : A i = 0
    · right
      exact h.right i (fun hb => hi (by rw [Pi.sub_apply, ha, hb, sub_self]))
    · exact Or.inl (h.left i ha)

theorem strict_physical (q : C22ProjectiveRoot) (p : Masks) (hf : Fits p)
    (hr : (c22OrderedFourierMinor q p.1 p.2).rank < p.1.card) :
    majority p.2 + doubles p.1 < p.1.card := by
  obtain ⟨A, B, h⟩ := physical_channels hr
  have ht := key_total p.2
  have hc := key_majority p.2
  have hi := key_inter p.1
  have ha := le_max_left (keys p.2 0).card (keys p.2 1).card
  have hb := le_max_right (keys p.2 0).card (keys p.2 1).card
  have hfit := hf.2
  obtain ⟨hu, hv⟩ := strict_cuts h (by omega) (by omega)
  have hU := Finset.card_union_add_card_inter (keys p.1 0) (keys p.1 1)
  have hT := key_total p.1
  have hmax := max_lt_iff.mpr ⟨hu, hv⟩
  omega

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
