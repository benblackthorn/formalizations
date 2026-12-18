module

public import ConductorDescent.Interval.NineteenLengths
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.ShortRows

/-!
# Long blocks in a forty-term corrected list

The length budget leaves only two partitions with six parts and a
prime above seven. Two occurrences of that prime leave at most two
other parts.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z w : ℂ}

/-- Length facts at one nonidentity lag of a pair of order nineteen. -/
structure Forty (L : List ℕ) : Prop where
  costs : Budget L
  sum : L.sum = 40
  even : L.length % 2 = 0

/-- The local hypotheses used for a pair of order nineteen. -/
structure Pair (k : ℕ) (A B : G → ℂ) : Prop where
  odd : Odd k
  least : 5 = k.minFac
  size : Fintype.card G = 19
  mem : (A, B) ∈ legendrePairs k G

theorem Pair.swap (h : Pair k A B) : Pair k B A :=
  ⟨h.odd, h.least, h.size, swap_pair h.mem⟩

theorem Pair.hk (h : Pair k A B) : k ≠ 0 := h.odd.pos.ne'

theorem Pair.row (h : Pair k A B) : IsRow k A := h.mem.1

theorem Pair.lag (h : Pair k A B) (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L := by
  exact lengths (five_lags h.odd h.least h.size.le h.mem t ne)

theorem Pair.forty (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L) :
    Forty L := by
  have sum := pack.total.trans (corrected_length A B t)
  rw [h.size] at sum
  exact ⟨budget h.least pack, sum, by rw [parity h.odd pack, sum]⟩

theorem Forty.sizes (h : Forty L) :
    L.length ≤ 4 ∨ L.length = 6 ∨ (L.length = 8 ∧ L.count 5 = 8) := by
  obtain ⟨⟨_,_,_⟩,_,_⟩ := h
  omega

theorem Forty.six (h : Forty L) (size : L.length = 6) :
    L.count 5 + L.count 7 + L.count 11 + L.count 13 = L.length ∧
      (13 ∈ L → L.count 5 = 4 ∧ L.count 7 = 1 ∧ L.count 13 = 1 ∧ L.count 11 = 0) ∧
      (11 ∈ L → L.count 5 = 3 ∧ L.count 7 = 2 ∧ L.count 11 = 1 ∧ L.count 13 = 0) := by
  obtain ⟨⟨_,_,_⟩,_,_⟩ := h
  simp only [← List.count_pos_iff]
  omega

theorem Forty.two_thirteens (h : Forty L) (many : 2 ≤ L.count 13) :
    L.length = 4 ∧ L.count 7 = 2 ∧ L.count 13 = 2 := by
  obtain ⟨⟨_,_,_⟩,_,_⟩ := h
  have len : L.length = 4 := by by_cases e : L.length = 2 <;> omega
  omega

theorem Forty.two_elevens (h : Forty L) (many : 2 ≤ L.count 11) :
    L.length = 4 ∧
      (13 ∈ L ∨ (L.count 7 = 1 ∧ L.count 11 = 3)) := by
  obtain ⟨⟨_,_,_⟩,_,_⟩ := h
  simp only [← List.count_pos_iff]
  have len : L.length = 4 := by by_cases e : L.length = 2 <;> omega
  omega

theorem Forty.both (h : Forty L) (l : 11 ∈ L) (r : 13 ∈ L) : L.length ≤ 4 := by
  obtain ⟨⟨_,_,_⟩,_,_⟩ := h
  have := List.count_pos_iff.mpr l
  have := List.count_pos_iff.mpr r
  omega

end ConductorDescent.Interval.Nineteen
