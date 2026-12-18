module

public import ConductorDescent.Interval.Upper.BlockCounts

/-!
# Only mixed directions remain away from both sets of axis lines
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

/-- Ordered pairs of block indices joining an eleven to a thirteen in either direction. -/
@[expose]
noncomputable def mixedDirections (w : Triple k A) :=
  w.indices 11 ×ˢ w.indices 13 ∪ w.indices 13 ×ˢ w.indices 11

theorem mixed_size (w : Triple k A) :
    w.mixedDirections.card ≤ 2 * (w.indices 11).card * (w.indices 13).card := by
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, mul_comm (w.indices 13).card, two_mul, add_mul]

end Triple

namespace Located

variable {i l : Fin 3} {x y : G} {S F : Finset ℂ} (u : Located w)

theorem block_power (first : x ∈ u.sites i) :
    A x ^ w.width i = w.phase i ^ w.width i := by
  have mem : A x ∈ w.part i := by rw [← u.values]; exact Multiset.mem_map.mpr ⟨x, first, rfl⟩
  exact cycle_power (w.facts i).1 (Multiset.mem_of_le (w.facts i).2.2.2.1 mem)

theorem power_at (width : w.width i = q) (first : x ∈ u.sites i) :
    A x ^ q = w.phase i ^ q := width ▸ u.block_power first

theorem on_line (hk : k ≠ 0) (row : IsRow k A) (first : x ∈ u.sites i)
    (last : y ∈ u.sites l) (a : w.width i = q) (b : w.width l = q)
    (one : 1 ∈ F) (sub : ratios S ⊆ F)
    (both : i ≠ l → w.phase i ^ q ∈ S ∧ w.phase l ^ q ∈ S) :
    (A x * star (A y)) ^ q ∈ F := by
  by_cases diff : i = l
  · subst l
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow,
      u.power_at a first, u.power_at a last, div_self (pow_ne_zero _ (letter_ne_zero hk
        (w.facts _).2.2.1))]
    exact one
  exact Further.Range.ordinary hk (row y) ((u.power_at a first).symm ▸ (both diff).1)
    ((u.power_at b last).symm ▸ (both diff).2) one sub

theorem mixed (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes) (ret : w.Retains S)
    {D : Finset ℂ} (f : 1 ∈ F) (s : ratios S ⊆ F) (d : 1 ∈ D) (h : ratios (w.axis 13) ⊆ D)
    (first : x ∈ u.sites i) (last : y ∈ u.sites l) (height : (A x * star (A y)) ^ 143 = 1)
    (left : (A x * star (A y)) ^ 11 ∉ F) (right : (A x * star (A y)) ^ 13 ∉ D) :
    (i, l) ∈ w.mixedDirections := by
  have tag : w.tag i = w.tag l := by
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow,
      u.value two first, u.value two last] at height
    exact (div_eq_one_iff_eq (w.tag_ne hk l)).mp height
  have mem {i q} (e : w.width i = q) : i ∈ w.indices q := mem_filter.mpr ⟨mem_univ _, e⟩
  rcases two i with a | a <;> rcases two l with b | b
  · exact (left (u.on_line hk row first last a b f s fun ne =>
      ⟨ret i l ne a b tag, ret l i ne.symm b a tag.symm⟩)).elim
  · exact mem_union_left _ (mem_product.mpr ⟨mem a, mem b⟩)
  · exact mem_union_right _ (mem_product.mpr ⟨mem a, mem b⟩)
  exact (right (u.on_line hk row first last a b d h fun _ =>
    ⟨Triple.axis_mem a, Triple.axis_mem b⟩)).elim

end Located

end ConductorDescent.Interval.Upper
