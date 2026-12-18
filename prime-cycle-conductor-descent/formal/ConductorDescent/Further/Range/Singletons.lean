module

public import ConductorDescent.Further.Range.Directions

/-!
# The two edges at an isolated letter

At fixed lag a singleton can affect just its incoming and outgoing
products. If two products leave the fixed set, both are forced.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

variable [Fintype G] [Group G]

/-- Sites whose forward products contribute to the outside count. -/
@[expose]
noncomputable def exceptional (d : ℕ) (F : Finset ℂ) (A : G → ℂ) (t : G) :=
  univ.filter fun x => (A x * star (A (x * t))) ^ d ∉ F

theorem outside_lag (d : ℕ) (one : (1 : ℂ) ∈ F) (A B : G → ℂ) (t : G) :
    outside d F (rowBag (correctedList A B t)) =
      (exceptional d F A t).card + (exceptional d F B t).card := by
  let f := fun i => (correctedList A B t i) ^ d ∉ F
  have eq : outside d F (rowBag (correctedList A B t)) = (univ.filter f).card := by
    unfold outside rowBag
    rw [Multiset.map_map, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [eq, exceptional, exceptional, card_filter, card_filter, card_filter, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, one_pow, one, not_true, ↓reduceIte, zero_add]
  rfl

theorem no_outside (hk : k ≠ 0) (row : IsRow k A)
    (one : (1 : ℂ) ∈ F) (sub : ratios S ⊆ F)
    (labels : ∀ x, A x ^ d ∈ S) (t : G) : (exceptional d F A t).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
  exact (mem_filter.mp hx).2 (ordinary hk (row _) (labels x) (labels _) one sub)

theorem two_outside (hk : k ≠ 0) (row : IsRow k A)
    (one : (1 : ℂ) ∈ F) (sub : ratios S ⊆ F)
    {o : G} (ho : A o = 1) (labels : ∀ x, x ≠ o → A x ^ d ∈ S) (t : G) :
    (exceptional d F A t).card ≤ 2 ∧
      ((exceptional d F A t).card = 2 → ∀ x, x * t = o → A x ^ d ∉ F) := by
  classical
  have edge : exceptional d F A t ⊆ {o, o * t⁻¹} := by
    intro x hx
    by_contra bad
    simp only [mem_insert, mem_singleton, not_or] at bad
    exact (mem_filter.mp hx).2 (ordinary hk (row _) (labels _ bad.1)
      (labels _ (fun e => bad.2 (eq_mul_inv_of_mul_eq e))) one sub)
  have cap : ({o, o * t⁻¹} : Finset G).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  refine ⟨(card_le_card edge).trans cap, fun full x e => ?_⟩
  have eq := eq_of_subset_of_card_le edge (cap.trans full.ge)
  have hx : x ∈ exceptional d F A t := by
    rw [eq]
    exact mem_insert.mpr (.inr (mem_singleton.mpr (eq_mul_inv_of_mul_eq e)))
  simpa only [e, ho, star_one, mul_one] using (mem_filter.mp hx).2

theorem left_ratios : ratios S ⊆ fixed S T :=
  fun _ h => mem_insert.mpr (.inr (mem_union.mpr (.inl h)))

theorem right_ratios : ratios T ⊆ fixed S T :=
  fun _ h => mem_insert.mpr (.inr (mem_union.mpr (.inr h)))


end ConductorDescent.Further.Range
