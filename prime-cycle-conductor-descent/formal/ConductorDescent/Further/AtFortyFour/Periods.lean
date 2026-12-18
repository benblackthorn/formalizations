module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

/-!
# Periods and intersections of a finite set

The period group acts freely on the set and on every intersection
with a translate. If every such intersection is empty or full,
any point of the set identifies it with the group of periods.
-/

public section

namespace ConductorDescent.FortyFour

open Finset
open scoped Pointwise

variable {G : Type*} [CommGroup G]

/-- The sites that land in `s` after right translation by `t`. -/
@[expose]
def move (s : Finset G) (t : G) : Finset G :=
  s.map (Equiv.mulRight t⁻¹).toEmbedding

theorem mem_move (s : Finset G) (t x : G) : x ∈ move s t ↔ x*t ∈ s := by
  simp [move]

theorem size_move (s : Finset G) (t : G) : (move s t).card = s.card :=
  card_map _

/-- The subgroup of right translations preserving membership in `s`. -/
@[expose]
def periods (s : Finset G) : Subgroup G where
  carrier := {t | ∀ x, x*t ∈ s ↔ x ∈ s}
  one_mem' := by simp
  mul_mem' := by
    intro t u ht hu x
    rw [← mul_assoc, hu, ht]
  inv_mem' := by
    intro t ht x
    simpa using (ht (x*t⁻¹)).symm

theorem periods_dvd (s : Finset G) : Nat.card (periods s) ∣ s.card := by
  have eq : ((s : Set G) * (periods s : Set G)) = s := by
    ext x
    rw [Set.mem_mul]
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ (hb a).mpr ha,
      fun hx => ⟨x, hx, 1, (periods s).one_mem, mul_one x⟩⟩
  have huge := (periods s).card_mul_eq_card_subgroup_mul_card_quotient (s : Set G)
  rw [eq] at huge
  change Nat.card (↥s) = _ at huge
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at huge
  exact ⟨_, huge⟩

variable [DecidableEq G]

theorem full_overlap (s : Finset G) (t : G) (h : (s ∩ move s t).card = s.card) :
    t ∈ periods s := by
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₂ := move s t) (s₁ := s)) h.ge
  have same : s = move s t := eq_of_subset_of_card_le
    (eq.symm.subset.trans inter_subset_right) (size_move _ _).le
  intro x
  rw [← mem_move]
  exact (congrArg (fun y => x ∈ y) same.symm).to_iff

theorem whole_or_empty [Fintype G] (s : Finset G) (hs : s.Nonempty)
    (pure : ∀ t, (s ∩ move s t).card = 0 ∨ (s ∩ move s t).card = s.card) :
    s.card ∣ Fintype.card G := by
  classical
  obtain ⟨x, hx⟩ := hs
  have eq : s = (periods s).carrier.toFinset.map (Equiv.mulLeft x).toEmbedding := by
    ext y
    rw [mem_map]
    constructor
    · intro hy
      have hit : x ∈ s ∩ move s (x⁻¹*y) :=
        mem_inter.mpr ⟨hx, (mem_move _ _ _).mpr (by simpa using hy)⟩
      have nz := (card_pos.mpr ⟨_, hit⟩).ne'
      have stab := full_overlap s _ ((pure _).resolve_left nz)
      exact ⟨x⁻¹*y, Set.mem_toFinset.mpr stab, mul_inv_cancel_left _ _⟩
    rintro ⟨g, hg, rfl⟩
    have hm : g ∈ periods s := Set.mem_toFinset.mp hg
    exact (hm x).mpr hx
  have d := (periods s).card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at d
  rw [eq, card_map, Set.toFinset_card]
  rw [Nat.card_eq_fintype_card] at d
  exact d

end ConductorDescent.FortyFour
