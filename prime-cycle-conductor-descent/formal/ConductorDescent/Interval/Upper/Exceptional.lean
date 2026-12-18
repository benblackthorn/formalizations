module

public import ConductorDescent.Interval.Upper.TwoPrimes

/-!
# At most two products per row and lag can involve the singleton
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

namespace Located

variable [Group G] (u : Located w)

/-- Positions at which a quotient may involve the singleton. -/
@[expose]
noncomputable def exceptional (t : G) : Finset G :=
  u.rest ∪ u.rest.image (· * t⁻¹)

theorem two_exceptions (t : G) : (u.exceptional t).card ≤ 2 := by
  calc
    _ ≤ u.rest.card + (u.rest.image (· * t⁻¹)).card := card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add u.small (card_image_le.trans u.small)

theorem ordinary {x t : G} (ord : x ∉ u.exceptional t) :
    ∃ i j, x ∈ u.sites i ∧ x * t ∈ u.sites j := by
  obtain ⟨i, l⟩ := (u.covers x).resolve_left (fun h => ord (mem_union_left _ h))
  obtain ⟨j, r⟩ := (u.covers (x * t)).resolve_left (fun h =>
    ord (mem_union_right _ (mem_image.mpr ⟨_, h, mul_inv_cancel_right x t⟩)))
  exact ⟨i, j, l, r⟩

theorem direction (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes) {i j : Fin 3}
    {x t : G} (l : x ∈ u.sites i) (r : x * t ∈ u.sites j) :
    (A x * star (A (x * t))) ^ 143 = w.tag i / w.tag j := by
  rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow, u.value two l, u.value two r]

theorem count (t : G) (z : ℂ) :
    powerCount 143 z (products t A) =
      (univ.filter fun x => (A x * star (A (x * t))) ^ 143 = z).card := by
  rw [products, powerCount_row, card_filter]

theorem count_lower (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes)
    (i j : Fin 3) (t : G) :
    cuts (u.sites i) (u.sites j) t ≤ powerCount 143 (w.tag i / w.tag j) (products t A) := by
  rw [count]
  apply card_le_card
  intro x h
  obtain ⟨l, r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, u.direction hk row two l r⟩

end Located

end ConductorDescent.Interval.Upper
