module

public import ConductorDescent.Applications.ModularTests
import ConductorDescent.Applications.LiftingDigits
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Boundary.Roots

/-!
# Descent with at most two occupied low digits

The centered representatives work simultaneously in both rows, even if
the two nonzero digits are opposite. This gives a reduction to the native
alphabet whenever the modular tests force both rows to have small support.
-/

public section

namespace ConductorDescent

private def centered (d : ZMod 5) : ℤ :=
  if d.val ≤ 2 then d.val else (d.val : ℤ) - 5

private theorem centered_sub (a b : ZMod 5) (h : a = 0 ∨ b = 0 ∨ a = b) :
    centered (a - b) = centered a - centered b := by
  revert a b
  decide

variable {G : Type*} [Fintype G]

private theorem binary_lift {u : G → ZMod 5} (hu : ModularRow u)
    (hc : (Finset.univ.image u).card ≤ 2) : RespectsDifferences centered u := by
  intro x y
  apply centered_sub
  by_contra h
  push Not at h
  have hs : {0, u x, u y} ⊆ Finset.univ.image u := by
    refine Finset.insert_subset hu.zero_mem (Finset.insert_subset ?_ ?_)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have ht := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm h.1, Ne.symm h.2.1]),
    Finset.card_insert_of_notMem (by simp [h.2.2]), Finset.card_singleton] at ht
  omega

variable [Group G]

/-- The finite assertion that every compatible pair of low-digit words has
at most two occupied residues in each row. -/
@[expose]
def BinarySupport (G : Type*) [Fintype G] [Group G] : Prop :=
  ∀ u v : G → ZMod 5, ModularCounts u v →
    (Finset.univ.image u).card ≤ 2 ∧ (Finset.univ.image v).card ≤ 2

/-- When the modular comparison gives binary supports, one can remove a
factor of five while retaining the normalized pair equations. -/
theorem descend_binary (hb : BinarySupport G) {n : ℕ}
    (h : (normalizedPairs (5 ^ (n + 2)) G).Nonempty) :
    (normalizedPairs (5 ^ (n + 1)) G).Nonempty := by
  obtain ⟨⟨A, B⟩, hAB⟩ := h
  have hζ := Boundary.root_primitive (5 ^ (n + 2)) (pow_ne_zero _ (by decide))
  obtain ⟨e, he⟩ := row_exponents hζ hAB.1.1
  obtain ⟨f, hf⟩ := row_exponents hζ hAB.1.2.1
  have ht := modular_counts hζ hAB e f he hf
  obtain ⟨ha, hc⟩ := hb _ _ ht
  exact ⟨_, remove_low_digit hζ hAB e f he hf (r := centered) (by decide) (by decide)
    (binary_lift ht.1 ha) (binary_lift ht.2.1 hc)⟩

/-- Iterating the binary descent reaches the fifth-root alphabet. -/
theorem descend_to_five (hb : BinarySupport G) {n : ℕ}
    (h : (normalizedPairs (5 ^ (n + 1)) G).Nonempty) :
    (normalizedPairs 5 G).Nonempty := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (descend_binary hb h)

end ConductorDescent
