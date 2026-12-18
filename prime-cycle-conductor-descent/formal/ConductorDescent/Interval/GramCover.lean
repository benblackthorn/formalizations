module

public import ConductorDescent.Interval.GramForm

/-!
# Integral generation modulo the radical

Replacing a generator by its difference with another preserves the
span. A generator equivalent to another modulo the radical can be
discarded outright.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

namespace Data

variable (A : Data I) {S T : Finset (V I)} {x y : V I}

/-- The integral span with the radical adjoined. -/
@[expose]
def hull (S : Finset (V I)) : Submodule ℤ (V I) :=
  Submodule.span ℤ (↑S : Set (V I)) ⊔ LinearMap.ker A.B

theorem in_hull (hx : x ∈ S) : x ∈ A.hull S :=
  Submodule.mem_sup.mpr ⟨x, Submodule.subset_span hx, 0, Submodule.zero_mem _, add_zero _⟩

private theorem cover (gen : ∀ i, atom i ∈ A.hull S)
    (inc : ∀ z ∈ S, z ∈ A.hull T) : ∀ i, atom i ∈ A.hull T := by
  have le : A.hull S ≤ A.hull T := sup_le (Submodule.span_le.mpr inc) le_sup_right
  exact fun i => le (gen i)

theorem erase_cover (gen : ∀ i, atom i ∈ A.hull S)
    (hy : y ∈ S) (ne : x ≠ y) (eq : A.B (x - y) = 0) :
    ∀ i, atom i ∈ A.hull (S.erase x) := by
  apply A.cover gen
  intro z hz
  by_cases h : z = x
  · subst z
    exact Submodule.mem_sup.mpr ⟨y, Submodule.subset_span (mem_erase.mpr ⟨ne.symm, hy⟩),
      x - y, LinearMap.mem_ker.mpr eq, add_sub_cancel _ _⟩
  exact A.in_hull (mem_erase.mpr ⟨h, hz⟩)

theorem replace_cover (gen : ∀ i, atom i ∈ A.hull S)
    (hy : y ∈ S) (ne : x ≠ y) :
    ∀ i, atom i ∈ A.hull (insert (x - y) (S.erase x)) := by
  apply A.cover gen
  intro z hz
  by_cases h : z = x
  · subst z
    have sum := Submodule.add_mem (A.hull (insert (x - y) (S.erase x)))
      (A.in_hull (mem_insert_self _ _))
      (A.in_hull (mem_insert_of_mem (mem_erase.mpr ⟨ne.symm, hy⟩)))
    rwa [sub_add_cancel] at sum
  exact A.in_hull (mem_insert_of_mem (mem_erase.mpr ⟨h, hz⟩))

end Data

/-- An integral linear combination of selected roots. -/
@[expose]
def combine (S : Finset (V I)) (c : V I → ℤ) : V I := ∑ x ∈ S, c x • x

namespace Data

variable (A : Data I) {S : Finset (V I)}

/-- Every original generator is represented modulo the radical by
an integral linear combination of the chosen roots. -/
theorem coefficients (gen : ∀ i, atom i ∈ A.hull S) :
    ∃ c : I → V I → ℤ, ∀ i, A.B (combine S (c i)) = A.B (atom i) := by
  have each (i : I) : ∃ f : V I → ℤ, A.B (combine S f) = A.B (atom i) := by
    obtain ⟨y, hy, z, hz, eq⟩ := Submodule.mem_sup.mp (gen i)
    obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hy
    refine ⟨f, ?_⟩
    rw [combine, hf, ← eq, map_add, LinearMap.mem_ker.mp hz, add_zero]
  exact ⟨fun i => Classical.choose (each i), fun i => Classical.choose_spec (each i)⟩

end Data

end ConductorDescent.Interval.Gram
