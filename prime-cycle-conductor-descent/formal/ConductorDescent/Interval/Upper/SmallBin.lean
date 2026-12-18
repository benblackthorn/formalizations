module

public import ConductorDescent.Interval.Upper.UniqueEdge
import ConductorDescent.Interval.PackSize
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Small counts of 143rd powers at orders 34, 36 and 38

For a corrected list split into cycles of lengths 11, 13 and 17,
each label of multiplicity below eleven occurs at most twice.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

variable {L : List ℕ}

theorem small_weight (b : Bounds k 11 G) (pack : Time.Packing k X L)
    (hi : ∀ r ∈ L, r ≤ 17) (small : powerCount 143 z X < 11) :
    11 * L.length + 6 * powerCount 143 z X ≤ L.sum ∧ L.sum ≤ 17 * L.length := by
  induction pack with
  | nil => simp [powerCount]
  | @cons r a X L rp rd ha _ ih =>
    have top := hi r List.mem_cons_self
    have low := b.low rp rd
    rw [powerCount_add] at small ⊢
    obtain ⟨lo, up⟩ := ih (fun s h => hi s (List.mem_cons_of_mem _ h)) (by omega)
    rw [List.sum_cons, List.length_cons]
    by_cases dv : r ∣ 143
    · have h := SmallNorm.count_full rp dv a z
      split at h <;> omega
    have h := SmallNorm.count_coprime b.odd.pos ha rp (rp.coprime_iff_not_dvd.mpr dv) z
    have := outside_large b rp rd dv
    split at h <;> omega

variable [Group G] {t : G}

theorem width_bound (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (u : Located w) (y : Located v)
    (pack : Time.Packing k (rowBag (correctedList A B t)) L) :
    ∀ r ∈ L, r ≤ 17 := by
  intro r mem
  by_cases dv : r ∣ 143
  · obtain ⟨rp, _⟩ := pack.part mem
    rcases rp.dvd_mul.mp (show r ∣ 11 * 13 from dv) with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 11) h).trans (by decide)
    exact (Nat.le_of_dvd (by decide : 0 < 13) h).trans (by decide)
  let P := tripleEdges.image w.ratio
  let Q := tripleEdges.image v.ratio
  have l : P.card ≤ 6 := card_image_le.trans Triple.edges_size.le
  have rgt : Q.card ≤ 6 := card_image_le.trans Triple.edges_size.le
  have upper := supply_le b.hk.ne_zero pair left right u y pack mem dv
    (mem_insert_self 1 (P ∪ Q))
    (fun a c ac => mem_insert_of_mem (mem_union_left _ (mem_image.mpr
      ⟨(a, c), mem_tripleEdges ac, rfl⟩)))
    (fun a c ac => mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨(a, c), mem_tripleEdges ac, rfl⟩)))
  have := card_union_le P Q
  have := card_insert_le (1 : ℂ) (P ∪ Q)
  omega

theorem at_most_two (b : Bounds k 11 G)
    (n : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38)
    (pack : Time.Packing k (rowBag (correctedList A B t)) L) (hi : ∀ r ∈ L, r ≤ 17)
    (small : powerCount 143 z (rowBag (correctedList A B t)) < 11) :
    powerCount 143 z (rowBag (correctedList A B t)) ≤ 2 := by
  obtain ⟨l, h⟩ := small_weight b pack hi small
  obtain ⟨_, ⟨i, par⟩, _⟩ := pack.reserve b.odd b.least
  have len := pack.total.trans (corrected_length A B t)
  omega

end ConductorDescent.Interval.Upper
