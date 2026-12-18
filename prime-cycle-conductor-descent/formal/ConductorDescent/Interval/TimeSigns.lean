module

public import ConductorDescent.Interval.TimeRectangles
import ConductorDescent.Interval.TimeMixedCounts
import ConductorDescent.Interval.TimeNegative
import ConductorDescent.Interval.ShortRows

/-!
# The signs at order twenty-seven

For least prime seven, a positive row would force a thirteen at each nonidentity lag.
After the ninety-first power, a common outside cycle is visible
on at most eighteen directed edges. One of its nonidentity labels
has a unique edge. The rectangle residue excludes it.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {k b : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {w : Fin b → ℕ}

private theorem obstruction (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (plus : Thirteens k A)
    (U : PowerPartition 91 A positiveSizes) (V : PowerPartition 91 B w)
    (sizes : (edges 3 b).card ≤ 18 ∧
      ∀ e ∈ edges 3 b, Allowed (edgeSizes positiveSizes w e)) : False := by
  let S := insert 1 ((edges 3 b).image (edgeRatio U V))
  have few : S.card ≤ 19 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans sizes.1))
  have all (t : G) : ∀ z ∈ rowBag (correctedList A B t), z ^ 91 ∈ S :=
    support ko.pos pair.1 pair.2.1 U V t
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, ns⟩ := exists_ne (1 : G)
  obtain ⟨L, h, len⟩ := lag least n ko pair ns
  have hit := h.thirteen ko least n len pair.1 plus
  obtain ⟨q, qp, lo, ne, T, line⟩ := h.find_outside ko.pos least len hit (all s)
  have cover : T.erase 1 ⊆ (edges 3 b).image (edgeRatio U V) := by
    intro z hz
    obtain ⟨nz, mem⟩ := mem_erase.mp hz
    exact (mem_insert.mp (line.1 mem)).resolve_left nz
  obtain ⟨c, hc, e, he, _, val, unique⟩ := light_fiber (edges 3 b) ∅ _ cover (by
    have bound := card_le_card (show T ⊆ insert 1 (T.erase 1) by
      intro z hz
      by_cases eq : z = 1
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨eq, hz⟩)))
    have := card_insert_le 1 (T.erase 1)
    have := line.2.1
    have := sizes.1
    rw [card_empty]
    omega)
  obtain ⟨nc, mem⟩ := mem_erase.mp hc
  obtain ⟨P, Q, dis, dims, count⟩ := edge_cuts ko.pos pair.1 pair.2.1 U V he nc val unique
  have ok : Allowed (P.card, Q.card) := dims ▸ sizes.2 e he
  apply rectangle n dis ok (v := if q = 11 then 2 else 1) (by split <;> decide)
    (by split <;> decide)
  intro t nt
  obtain ⟨M, j, sum⟩ := lag least n ko pair nt
  have found := j.thirteen ko least n sum pair.1 plus
  rw [← count t]
  exact j.mixed_count ko.pos least sum found (all t) few qp lo ne line mem

theorem minus (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (sign : rowSum B = -1 ∨ rowSum B = 1) :
    rowSum A ≠ 1 := by
  intro sum
  have plus := positive ko least n pair sum
  obtain ⟨U⟩ := plus_table (by decide : 13 ∣ 91) plus
  rcases sign with neg | pos
  · have row := negative ko least n (swap_pair pair) neg
    obtain ⟨V⟩ := minus_table ko.pos.ne' (by decide : 7 ∣ 91) pair.2.1 row
    exact obstruction ko least n pair plus U V both_edges
  · have other := positive ko least n (swap_pair pair) pos
    obtain ⟨V⟩ := plus_table (by decide : 13 ∣ 91) other
    exact obstruction ko least n pair plus U V plus_edges

end ConductorDescent.Interval.Time
