module

public import ConductorDescent.Applications.DifferenceSpan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Five affine types of triples in the twenty-nine sites

Send two prescribed points to zero and one. Permuting the three
points gives at most six possible third coordinates. A direct check over
the remaining field element chooses one of 2, 3, 4, 5 and 9.
-/

public section

namespace ConductorDescent.DifferenceTests

/-- Apply an affine map to the positions of a single mask. -/
@[expose]
def transform (a b : ZMod 29) (S : Finset (ZMod 29)) : Finset (ZMod 29) :=
  S.image fun x => a * x + b

private def maps (t a b : ZMod 29) : Prop :=
  a ≠ 0 ∧ (b = 0 ∨ a + b = 0 ∨ a * t + b = 0) ∧
    (b = 1 ∨ a + b = 1 ∨ a * t + b = 1) ∧
    (Normal b ∨ Normal (a + b) ∨ Normal (a * t + b))

private instance (t a b : ZMod 29) : Decidable (maps t a b) := by
  unfold maps Normal
  infer_instance

private theorem permutations :
    ∀ t : ZMod 29, t ≠ 0 → t ≠ 1 →
      maps t 1 0 ∨ maps t (-1) 1 ∨ maps t (t ^ 27) 0 ∨ maps t (-(t ^ 27)) 1 ∨
        maps t (-((1 - t) ^ 27)) ((1 - t) ^ 27) ∨
        maps t ((1 - t) ^ 27) (1 - (1 - t) ^ 27) := by decide

private theorem first_step (t : ZMod 29) (ht : t ≠ 0) (ht' : t ≠ 1) :
    ∃ a b z : ZMod 29, a ≠ 0 ∧ Normal z ∧ {0, 1, z} ⊆ transform a b {0, 1, t} := by
  have hm : ∃ a b, maps t a b := by
    rcases permutations t ht ht' with h | h | h | h | h | h <;> exact ⟨_, _, h⟩
  obtain ⟨a, b, ha, h₁, h₂, h₃⟩ := hm
  have he (x : ZMod 29) : x ∈ transform a b {0, 1, t} ↔
      b = x ∨ a + b = x ∨ a * t + b = x := by
    simp only [transform, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, exists_or, exists_eq_left, mul_zero, zero_add, mul_one]
  have hz : ∃ z, Normal z ∧ z ∈ transform a b {0, 1, t} := by
    rcases h₃ with h | h | h
    · exact ⟨_, h, (he _).mpr (Or.inl rfl)⟩
    · exact ⟨_, h, (he _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, h, (he _).mpr (Or.inr (Or.inr rfl))⟩
  obtain ⟨z, hz, hz'⟩ := hz
  exact ⟨a, b, z, ha, hz, Finset.insert_subset ((he _).mpr h₁)
    (Finset.insert_subset ((he _).mpr h₂) (Finset.singleton_subset_iff.mpr hz'))⟩

/-- Normalize an arbitrary triple using only the six permutations above. -/
theorem normalize (x y w : ZMod 29) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    ∃ a b z : ZMod 29, a ≠ 0 ∧ Normal z ∧ {0, 1, z} ⊆ transform a b {x, y, w} := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  let s := (y - x)⁻¹
  have hn : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hs : s ≠ 0 := by exact inv_ne_zero hn
  have h₁ : s * (y - x) = 1 := inv_mul_cancel₀ hn
  have ht : s * (w - x) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hxw.symm)
  have ht' : s * (w - x) ≠ 1 := by
    intro he
    exact hyw (sub_left_injective (mul_left_cancel₀ hs (h₁.trans he.symm)))
  obtain ⟨a, b, z, ha, hz, he⟩ := first_step _ ht ht'
  refine ⟨a * s, b - a * s * x, z, mul_ne_zero ha hs, hz, ?_⟩
  intro j hj
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (he hj)
  apply Finset.mem_image.mpr
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨x, by simp, by ring⟩
  · refine ⟨y, by simp, ?_⟩
    rw [← h₁]
    ring
  · exact ⟨w, by simp, by ring⟩

end ConductorDescent.DifferenceTests
