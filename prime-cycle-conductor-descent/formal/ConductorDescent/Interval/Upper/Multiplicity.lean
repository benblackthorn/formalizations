module

public import ConductorDescent.Further.Range.Extraction
import ConductorDescent.Interval.Realization

/-!
# Coincidences across disjoint parts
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

/-- Number of ordered pairs of occurrences, one from each bag, with equal letters. -/
@[expose]
noncomputable def coincidences (X Y : Multiset ℂ) : ℕ :=
  (X.map fun x => Y.count x).sum

variable {Z : Multiset ℂ}

private theorem left_add (X Y Z : Multiset ℂ) :
    coincidences (X + Y) Z = coincidences X Z + coincidences Y Z := by
  simp [coincidences]

private theorem right_add (X Y Z : Multiset ℂ) :
    coincidences X (Y + Z) = coincidences X Y + coincidences X Z := by
  induction X using Multiset.induction_on with
  | empty => simp [coincidences]
  | cons a X ih =>
    simp only [coincidences, Multiset.map_cons, Multiset.sum_cons, Multiset.count_add] at *
    omega

private theorem diagonal (X : Multiset ℂ) : X.card ≤ coincidences X X := by
  induction X using Multiset.induction_on with
  | empty => simp [coincidences]
  | cons a X ih =>
    rw [← Multiset.singleton_add, left_add, right_add, right_add, Multiset.card_add,
      Multiset.card_singleton]
    have : coincidences {a} {a} = 1 := by simp [coincidences]
    omega

private theorem offdiag (hx : z ∈ X) (hy : z ∈ Y) : 1 ≤ coincidences X Y := by
  obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hx
  have := Multiset.count_pos.mpr hy
  simp only [coincidences, Multiset.map_cons, Multiset.sum_cons]
  omega

/-- The two common letters may be equal. Each still accounts for
two ordered products. -/
theorem four_coincidences {a c : ℂ} (xa : a ∈ X) (ya : a ∈ Y) (xc : c ∈ X) (zc : c ∈ Z) :
    (X + (Y + Z)).card + 4 ≤ coincidences (X + (Y + Z)) (X + (Y + Z)) := by
  simp only [Multiset.card_add, left_add, right_add]
  have := diagonal X
  have := diagonal Y
  have := diagonal Z
  have := offdiag xa ya
  have := offdiag ya xa
  have := offdiag xc zc
  have := offdiag zc xc
  omega

variable [Group G]

theorem count_repeats (hk : k ≠ 0) (row : IsRow k B) :
    (∑ t ∈ univ.erase 1, repeats B t) + Fintype.card G = coincidences (rowBag B) (rowBag B) := by
  have eq (x t : G) : B x * star (B (x * t)) = 1 ↔ B (x * t) = B x := by
    rw [star_eq_inv hk (row _), ← div_eq_mul_inv,
      div_eq_one_iff_eq (letter_ne_zero hk (row _)), eq_comm]
  have id : repeats B 1 = Fintype.card G := by
    simp only [repeats, eq]
    simp
  rw [← id, sum_erase_add _ _ (mem_univ (1 : G)), coincidences]
  simp only [repeats, card_filter, eq]
  rw [sum_comm]
  have same : ((rowBag B).map fun x => (rowBag B).count x).sum =
      ∑ x, (rowBag B).count (B x) := by
    rw [rowBag, Multiset.map_map]
    rfl
  rw [same]
  apply sum_congr rfl
  intro x _
  rw [count_rowBag, occurrences, card_filter]
  exact Equiv.sum_comp (Equiv.mulLeft x) (fun y => if B y = B x then 1 else (0 : ℕ))

end ConductorDescent.Interval.Upper
