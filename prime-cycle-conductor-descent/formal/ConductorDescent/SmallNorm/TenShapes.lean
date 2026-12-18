module

public import ConductorDescent.SmallNorm.TenNumbers

/-!
# The exterior symbols of a companion

At most seven symbols can lie outside the base. If both free
triangles are exterior, a parity test or the singleton test
excludes each possible partition. Otherwise the exterior symbols
are empty or one full cycle.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

variable {W : Word} {f : Bool} {r : Fin 126}

/-- Exponents in the exterior block before the cyclic order is chosen. -/
@[expose]
def exterior (W : Word) : Multiset ℕ := (bag W).filter (105 ≤ ·)

/-- Relative exponents in an exterior cycle of length p and step s. -/
@[expose]
def outsideBlock (s p : ℕ) : Multiset ℕ := bag (fun i : Fin p => 105 + s * i.val)

/-- All possibilities with at most one exterior block. -/
@[expose]
def Single (W : Word) : Prop :=
  exterior W = 0 ∨ exterior W = outsideBlock 35 3 ∨
    exterior W = outsideBlock 21 5 ∨ exterior W = outsideBlock 15 7

private theorem double_shape : ∀ x y,
    (∀ i, double x y i < 210) ∧ (Single (double x y) ∨ x = 35 ∧ y = 35) := by
  intro x
  fin_cases x <;> unfold Single <;> decide +kernel

private theorem triangles_shape : ∀ x y,
    (∀ i, triangles x y i < 210) ∧ (Single (triangles x y) ∨ x = 35 ∧ y = 35) := by
  intro x
  fin_cases x <;> unfold Single <;> decide +kernel

private theorem shape (word : Second f W) :
    (∀ i, W i < 210) ∧
      (Single W ∨ (exterior W).card = 6 ∧ ∀ r, ¬ Admitted f W r) := by
  cases f
  · change Seventh W at word
    rcases word with ⟨x, y, _, rfl⟩ | ⟨x, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨bound, h | ⟨rfl, rfl⟩⟩ := double_shape x y
      · exact ⟨bound, .inl h⟩
      exact ⟨bound, .inr (by unfold Admitted; decide +kernel)⟩
    · have test : ∀ x, (∀ i, seven x i < 210) ∧ Single (seven x) := by
        unfold Single
        decide +kernel
      exact (test x).imp_right Or.inl
    have test : ∀ x, (∀ i, fixedSeventh x i < 210) ∧ Single (fixedSeventh x) := by
      unfold Single
      decide +kernel
    exact (test i).imp_right Or.inl
  change Fifteenth W at word
  rcases word with ⟨x, y, _, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨bound, h | ⟨rfl, rfl⟩⟩ := triangles_shape x y
    · exact ⟨bound, .inl h⟩
    exact ⟨bound, .inr (by unfold Admitted; decide +kernel)⟩
  · have test : ∀ x, (∀ i, three x i < 210) ∧ Single (three x) := by
      unfold Single
      decide +kernel
    exact (test x).imp_right Or.inl
  · have test : ∀ x, (∀ i, five x i < 210) ∧ Single (five x) := by
      unfold Single
      decide +kernel
    exact (test x).imp_right Or.inl
  have test : ∀ x, (∀ i, fixedFifteenth x i < 210) ∧ Single (fixedFifteenth x) := by
    unfold Single
    decide +kernel
  exact (test i).imp_right Or.inl

theorem outsideBlock_card (s p : ℕ) : (outsideBlock s p).card = p := bag_card _

theorem Second.bounds (word : Second f W) : (∀ i, W i < 210) ∧ (exterior W).card ≤ 7 := by
  obtain ⟨bound, choice⟩ := shape word
  refine ⟨bound, ?_⟩
  rcases choice with (h | h | h | h) | ⟨h, _⟩ <;> simp [h, outsideBlock_card]

theorem Second.single (word : Second f W) (ok : Admitted f W r) : Single W :=
  (shape word).2.resolve_right (fun h => h.2 _ ok)

end ConductorDescent.SmallNorm.Time.Ten
