module

public import ConductorDescent.Interval.AtomIntersect

/-!
# Smallest minimizers with a period

A repeated translate gives a common period to all translates.
Thus every nonempty intersection has at least two points. Distinct
translates are disjoint, so every product with this set has size
divisible by its size.
-/

public section

namespace ConductorDescent.Interval.Atom

universe u

open Boundary Finset
open scoped Classical Pointwise

variable {G : Type u} [CommGroup G] {T : Finset G}

private theorem repetition {x y : G} (ne : x ≠ y) (eq : T * {x} = T * {y}) :
    ∃ d : G, d ≠ 1 ∧ T * {d} = T := by
  refine ⟨x * y⁻¹, fun h => ne (mul_inv_eq_one.mp h), ?_⟩
  rw [← singleton_mul_singleton, ← mul_assoc, eq, mul_assoc, singleton_mul_singleton,
    mul_inv_cancel]
  exact mul_one T

private theorem multiply {d : G} (eq : T * {d} = T) (x z : G) (hz : z ∈ T * {x}) :
    z * d ∈ T * {x} := by
  have h : z * d ∈ T * {x} * ({d} : Finset G) := mul_mem_mul hz (mem_singleton_self _)
  rwa [mul_right_comm, eq] at h

variable [Fintype G] {B : Finset G}

theorem Minimal.disjoint (h : Minimal B T) {d : G} (ne : d ≠ 1) (eq : T * {d} = T)
    (x y : G) (diff : T * {x} ≠ T * {y}) : Disjoint (T * {x}) (T * {y}) := by
  apply disjoint_left.mpr
  intro z l r
  have unique := card_le_one.mp (h.sparse x y diff)
  have e := unique z (mem_inter.mpr ⟨l, r⟩) (z * d)
    (mem_inter.mpr ⟨multiply eq x z l, multiply eq y z r⟩)
  exact ne (mul_left_cancel (e.symm.trans (mul_one z).symm))

theorem Minimal.period_dvd (h : Minimal B T) {x y : G} (ne : x ≠ y)
    (eq : T * {x} = T * {y}) (S : Finset G) : T.card ∣ (T * S).card := by
  obtain ⟨d, nz, period⟩ := repetition ne eq
  let F := S.image fun w => T * {w}
  have diff : (F : Set (Finset G)).PairwiseDisjoint id := by
    intro U u V v e
    obtain ⟨a, _, rfl⟩ := mem_image.mp u
    obtain ⟨b, _, rfl⟩ := mem_image.mp v
    exact h.disjoint nz period a b e
  have cover : T * S = F.biUnion id := by
    ext z
    simp [F, mem_mul]
    exact ⟨fun ⟨a, l, b, r, e⟩ => ⟨b, r, a, l, e⟩,
      fun ⟨b, r, a, l, e⟩ => ⟨a, l, b, r, e⟩⟩
  rw [cover, card_biUnion diff]
  apply dvd_sum
  intro U u
  obtain ⟨a, _, rfl⟩ := mem_image.mp u
  simp

end ConductorDescent.Interval.Atom
