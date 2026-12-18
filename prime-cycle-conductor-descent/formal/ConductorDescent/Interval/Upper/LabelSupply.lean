module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.Interval.Upper.Exceptional
import ConductorDescent.Interval.TimeLines

/-!
# Twelve directed edges between distinct blocks across the two rows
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

namespace Triple

theorem edges_size : tripleEdges.card = 6 := by decide

/-- Label of an oriented edge. -/
@[expose]
noncomputable def ratio (w : Triple k A) (e : Fin 3 × Fin 3) :=
  w.tag e.1 / w.tag e.2

end Triple

variable [Group G] {D : Finset ℂ}

namespace Located

variable (u : Located w)

/-- Labels involving at least one singleton. -/
noncomputable def extra (t : G) := (u.exceptional t).image
  (fun x => (A x * star (A (x * t))) ^ 143)

theorem extra_le (t : G) : (u.extra t).card ≤ 2 := card_image_le.trans (u.two_exceptions t)

theorem supply (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes)
    (same : 1 ∈ D) (cover : ∀ i j, i ≠ j → w.tag i / w.tag j ∈ D) (t x : G) :
    (A x * star (A (x * t))) ^ 143 ∈ D ∪ u.extra t := by
  by_cases h : x ∈ u.exceptional t
  · exact mem_union_right _ (mem_image.mpr ⟨_, h, rfl⟩)
  obtain ⟨i, j, l, r⟩ := u.ordinary h
  rw [u.direction hk row two l r]
  apply mem_union_left
  by_cases eq : i = j
  · rwa [w.edge hk eq]
  exact cover i j eq

end Located

variable {L : List ℕ} {t : G}

theorem supply_le (hk : k ≠ 0) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (u : Located w) (y : Located v)
    (pack : Time.Packing k (rowBag (correctedList A B t)) L) (mem : q ∈ L) (free : ¬ q ∣ 143)
    (same : 1 ∈ D) (l : ∀ i j, i ≠ j → w.tag i / w.tag j ∈ D)
    (r : ∀ i j, i ≠ j → v.tag i / v.tag j ∈ D) :
    q ≤ D.card + 4 := by
  let S := D ∪ u.extra t ∪ y.extra t
  have all : ∀ z ∈ rowBag (correctedList A B t), z ^ 143 ∈ S := by
    intro z hz
    obtain ⟨(x | x), _, rfl⟩ := Multiset.mem_map.mp hz
    · cases x with
      | none =>
        change (1 : ℂ) ^ 143 ∈ S
        rw [one_pow]
        exact mem_union_left _ (mem_union_left _ same)
      | some x => exact mem_union_left _ (u.supply hk pair.1 left same l t x)
    cases x with
    | none =>
      change (1 : ℂ) ^ 143 ∈ S
      rw [one_pow]
      exact mem_union_left _ (mem_union_left _ same)
    | some x =>
      rcases mem_union.mp (y.supply hk pair.2.1 right same r t x) with a | a
      · exact mem_union_left _ (mem_union_left _ a)
      exact mem_union_right _ a
  obtain ⟨T, sub, sz, _⟩ := pack.band hk mem free all
  have hi := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le D (u.extra t)
  have := u.extra_le t
  have := y.extra_le t
  omega

end ConductorDescent.Interval.Upper
