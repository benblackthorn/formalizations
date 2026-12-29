module

public import Cyc22RestRepeated
public import Cyc22RestCoordinates

/-! The original signed 8+2 branch is impossible at every projective root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {X Y C D : Keys} {A B : Signal} {q : C22ProjectiveRoot}

theorem two_missing (p : Unequal X Y C D) :
    ∃ c a : F, a ≠ 0 ∧ c + -a ∉ X ∪ Y ∧ c+a ∉ X ∪ Y := by
  have hu : (X ∪ Y).card = 9 := by
    rw [Finset.card_union_of_disjoint p.apart, p.big, p.small]
  have he : (Finset.univ \ (X ∪ Y)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, field_size, hu]
  obtain ⟨c, a, ha, hu, hv⟩ := spatial_center he
  exact ⟨c, a, ha, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2⟩

theorem live_sum (p : Unequal X Y C D) (w : ChannelsAt q X Y C D A B) : A+B ≠ 0 := by
  apply EvenCenter.Upper.plus_live w
  rw [Finset.disjoint_iff_inter_eq_empty.mp p.apart, Finset.card_empty]
  exact Nat.zero_le _

theorem row_hole (w : ChannelsAt q X Y C D A B)
    {r : F} (h : r ∉ X ∪ Y) : (A+B) r = 0 := by
  have hx : A r = 0 := by
    by_contra hn
    exact h (Finset.mem_union.mpr (Or.inl (w.left r hn)))
  have hy : B r = 0 := by
    by_contra hn
    exact h (Finset.mem_union.mpr (Or.inr (w.right r hn)))
  rw [Pi.add_apply, hx, hy, zero_add]

theorem weight_live {x c a : F} (hm : c + -a ∉ X ∪ Y) (hp : c+a ∉ X ∪ Y)
    (hx : c+x ∈ Y) : holes a x ≠ 0 := by
  intro hh
  have hz : (x-a)*(x+a) = 0 := by
    calc
      _ = holes a x := by unfold holes; ring
      _ = 0 := hh
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero.mp h] at hx
    exact hp (Finset.mem_union.mpr (Or.inr hx))
  · have he : x = -a := by
      calc
        x = x+a-a := by ring
        _ = -a := by rw [h, zero_sub]
    rw [he] at hx
    exact hm (Finset.mem_union.mpr (Or.inr hx))

theorem exclude_eight (q : C22ProjectiveRoot) : ExcludeUnequal q := by
  intro X Y C D A B p w
  obtain ⟨c, a, ha, hm, hp⟩ := two_missing p
  obtain ⟨x, y, z, hxy, hxz, hyz, hY⟩ := three_about p.small c
  have h3 : (Finset.univ \ C).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, field_size, p.eight]
  obtain ⟨e, i, j, k, hijk, hij, hik, hjk, he⟩ := frequency_center h3
  have hspec : Within {e+i,e+j,e+k} (ft q (A+B)) := by
    rw [← he]
    intro r hr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => hr (w.plus r hc)⟩
  obtain ⟨L, M, N, hn, hL, hM, hf⟩ := physical_cofactors ha hij hik hjk hspec
    (live_sum p w) (row_hole w hm) (row_hole w hp)
  obtain ⟨t, u, htu, ht, hu⟩ := pair_about p.two e
  have hx := weight_live hm hp (show c+x ∈ Y by rw [hY]; simp)
  exact two_zeros ha hijk hij hik hjk hx hxy hxz htu
    (actual_zero p w hY hxy hxz hyz hn hL hM hf ht)
    (actual_zero p w hY hxy hxz hyz hn hL hM hf hu)

theorem only_fives {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ remainder q) :
    (keys p.2 0).card = 5 ∧ (keys p.2 1).card = 5 :=
  (actual h).balanced (exclude_eight q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
