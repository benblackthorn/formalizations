module

public import Cyc22SixPowerAnchor

/-! Two majority orientations, with the overlapping row set kept literal. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D E : Keys} {A B A' B' : Signal}

theorem exchange_rows (w : ChannelsAt q X Y C D A B) :
    ChannelsAt q Y X C D B A where
  left := w.right
  right := w.left
  plus := by rw [add_comm]; exact w.plus
  minus := by rw [← neg_sub]; exact cut_neg w.minus
  nontrivial := fun h => w.nontrivial ⟨h.2, h.1⟩

theorem exchange_columns (w : ChannelsAt q X Y C D A B) :
    ChannelsAt q X Y D C A (-B) where
  left := w.left
  right := by
    intro x hx
    exact w.right x (fun h => hx (by rw [Pi.neg_apply, h, neg_zero]))
  plus := by rw [← sub_eq_add_neg]; exact w.minus
  minus := by rw [sub_neg_eq_add]; exact w.plus
  nontrivial := fun h => w.nontrivial ⟨h.1, neg_eq_zero.mp h.2⟩

theorem gain_small (w : ChannelsAt q X Y C D A B) (v : ChannelsAt q X Y C E A' B')
    (ht : X.card + Y.card = 8) (hm : max X.card Y.card = 6)
    (hd : (X ∩ Y).card = 2) (hc : C.card = 5) (hi : 2 ≤ (D ∩ E).card) :
    Zeros E (ft q (A - B)) := by
  by_cases hxy0 : X.card ≤ Y.card
  · rw [max_eq_right hxy0] at hm
    have he : X ∩ Y = X := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun _ h => (Finset.mem_inter.mp h).1
      · omega
    have hxy : X ⊆ Y := by
      intro i h
      have h' : i ∈ X ∩ Y := by rw [he]; exact h
      exact (Finset.mem_inter.mp h').2
    have hr := gain (exchange_rows w) (exchange_rows v) hxy (by omega) hc (by omega)
    simpa only [neg_sub] using cut_neg hr
  · rw [max_eq_left (le_of_not_ge hxy0)] at hm
    have he : X ∩ Y = Y := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun _ h => (Finset.mem_inter.mp h).2
      · omega
    have hyx : Y ⊆ X := by
      intro i h
      have h' : i ∈ X ∩ Y := by rw [he]; exact h
      exact (Finset.mem_inter.mp h').1
    exact gain w v hyx (by omega) hc (by omega)

theorem gain_union (w : ChannelsAt q X Y C D A B) (v : ChannelsAt q X Y C E A' B')
    (ht : X.card + Y.card = 8) (hm : max X.card Y.card = 6)
    (hd : (X ∩ Y).card = 2) (hc : C.card = 5) (hi : 2 ≤ (D ∩ E).card) :
    ChannelsAt q X Y C (D ∪ E) A B := by
  refine {w with minus := ?_}
  intro t h
  rcases Finset.mem_union.mp h with h | h
  · exact w.minus t h
  · exact gain_small w v ht hm hd hc hi t h

theorem gain_union_left (w : ChannelsAt q X Y D C A B) (v : ChannelsAt q X Y E C A' B')
    (ht : X.card + Y.card = 8) (hm : max X.card Y.card = 6)
    (hd : (X ∩ Y).card = 2) (hc : C.card = 5) (hi : 2 ≤ (D ∩ E).card) :
    ChannelsAt q X Y (D ∪ E) C A B := by
  have h := gain_union (exchange_columns w) (exchange_columns v) ht hm hd hc hi
  simpa only [neg_neg] using exchange_columns h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
