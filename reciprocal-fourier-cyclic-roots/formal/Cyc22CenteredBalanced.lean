module

public import Cyc22CenteredFreeFrequencies
public import Cyc22CenteredSplit

/-! The directed 8+2 price contradiction, without a transpose or an assertion about q. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

open EightField.NoSpare

private theorem change_sign {q : C22ProjectiveRoot} {A B : Signal} {X Y C D : Keys}
    (h : ChannelsAt q X Y C D A B) : ChannelsAt q X Y D C A (-B) where
  left := h.left
  right := by
    intro t ht
    apply h.right t
    intro hz
    exact ht (by rw [Pi.neg_apply, hz, neg_zero])
  plus := by simpa only [sub_eq_add_neg] using h.minus
  minus := by simpa only [sub_neg_eq_add] using h.plus
  nontrivial := by
    intro hn
    exact h.nontrivial ⟨hn.1, neg_eq_zero.mp hn.2⟩

private theorem exclusive {C D : Keys} (hd : D.card = 2) (hi : (C ∩ D).card = 1) :
    ∃ x ∈ D, x ∉ C := by
  by_contra h
  have sub : D ⊆ C := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  rw [Finset.inter_eq_right.mpr sub] at hi
  omega

theorem no_eight_two {q : C22ProjectiveRoot} {A B : Signal} {X Y C D : Keys}
    (w : ChannelsAt q X Y C D A B) (hxy : Disjoint X Y) (hu : (X ∪ Y).card = 9)
    (hc : C.card = 8) (hd : D.card = 2) (hi : (C ∩ D).card = 1) : False := by
  obtain ⟨x, hx, hxc⟩ := exclusive hd hi
  obtain ⟨hs, hl, _, hn⟩ := plus_row w hxy
  have h9 : (insert x C).card = 9 := by rw [Finset.card_insert_of_notMem hxc, hc]
  have hq : ft q (A + B) x ≠ 0 := by
    intro hz
    have zeros : Zeros (insert x C) (ft q (A + B)) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hz
      · exact w.plus y hy
    exact hn (prime_cut hs zeros (by omega))
  obtain ⟨a, b, hab, ha, hb, _⟩ := missing_pair hu
  obtain ⟨u, v, huv, hu', hv', hrest⟩ := missing_pair h9
  have hxu : x ≠ u := fun h => hu' (Finset.mem_insert.mpr (Or.inl h.symm))
  have hxv : x ≠ v := fun h => hv' (Finset.mem_insert.mpr (Or.inl h.symm))
  have hthree : Within {x, u, v} (ft q (A + B)) := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : t = x
    · exact Or.inl h
    right
    apply hrest
    intro ht'
    rcases Finset.mem_insert.mp ht' with h' | ht'
    · exact h h'
    · exact ht (w.plus t ht')
  have hzero (i : F) (he : i ∉ X ∪ Y) : (A + B) i = 0 := by
    by_contra nz
    exact he (hs i nz)
  have price := three_cost q (A + B) hxu hxv huv hthree (hzero a ha) (hzero b hb)
  have small := small_cost (x := x) (d := det q a b u v) w.left hl price
  have htwice : ft q (A + B) x = 2 * ft q A x := by
    have he := w.minus x hx
    rw [Seed.fourier_sub, sub_eq_zero] at he
    rw [Seed.fourier_add, ← he, two_mul]
  exact impossible_price q hab huv hq htwice small

theorem balanced_only (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    (keys p.2 0).card = 5 ∧ (keys p.2 1).card = 5 := by
  rcases upper_split q hp with hb | ⟨hxy, he⟩
  · exact hb
  obtain ⟨A, B, w⟩ := physical_channels (rank_defect q hp)
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hs, _, _, _, hd⟩ := (mem_oneSites q p).mp hp.1
  have hsize := (mem_shape.mp hs).1
  have hu : (keys p.1 0 ∪ keys p.1 1).card = 9 := by
    have ht := Finset.card_union_add_card_inter (keys p.1 0) (keys p.1 1)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hxy, Finset.card_empty, key_total] at ht
    omega
  have hi := (key_inter p.2).trans hd
  exfalso
  rcases he with ⟨hc, hD⟩ | ⟨hD, hc⟩
  · exact no_eight_two w hxy hu hc hD hi
  · rw [Finset.inter_comm] at hi
    exact no_eight_two (change_sign w) hxy hu hD hc hi

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
