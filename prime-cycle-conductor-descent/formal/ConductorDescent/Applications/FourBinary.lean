module

import ConductorDescent.Applications.FourPattern
public import ConductorDescent.Applications.TripleWide
import Mathlib.Algebra.Field.ZMod

/-!
# A binary word requires every digit in the other row

A word using at most two digits can be sent onto a subset
of zero and one. Use the same multiplier on the opposite
word, translating its missing digit to four if possible.
-/

public section

namespace ConductorDescent.FourBlocks

open Triples

variable {u v : ResidueWord}

private theorem adjacent (hu : wordWidth u ≤ 2) :
    ∃ k c : ZMod 5, k ≠ 0 ∧ ∀ i,
      affineDigits k c u i = 0 ∨ affineDigits k c u i = 1 := by
  by_cases h : ∀ i, u i = u 1
  · exact ⟨1, -(u 1), by decide, fun i => .inl (by simp [affineDigits, h i])⟩
  push Not at h
  obtain ⟨j, hj⟩ := h
  have he : ({u j, u 1} : Finset _) = occupiedResidues u := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [Finset.card_pair hj]
    exact hu
  obtain ⟨k, c, hk, hz, ho⟩ :=
    (by decide : ∀ a b : ZMod 5, a ≠ b →
      ∃ k c, k ≠ 0 ∧ k * a + c = 0 ∧ k * b + c = 1) _ _ hj
  refine ⟨k, c, hk, fun i => ?_⟩
  have hi : u i ∈ occupiedResidues u := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← he, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h | h <;> simp [affineDigits, h, hz, ho]

private theorem relabel {k : ZMod 5} (hk : k ≠ 0) (c : ZMod 5) :
    wordWidth (affineDigits k c v) = wordWidth v := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hi : Function.Injective (fun d : ZMod 5 => k * d + c) := by
    intro d e h
    simpa only [add_left_inj, mul_right_inj' hk] using h
  have he : occupiedResidues (affineDigits k c v) =
      (occupiedResidues v).image (fun d => k * d + c) := by
    rw [occupiedResidues, occupiedResidues, Finset.image_image]
    rfl
  rw [wordWidth, he, Finset.card_image_of_injective _ hi, wordWidth]

theorem no_two_four (hl : LagTests u v) (hc : Congruent v) (hu : wordWidth u ≤ 2) :
    wordWidth v ≠ 4 := by
  intro hv
  have hh : (occupiedResidues v).card < (Finset.univ : Finset (ZMod 5)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_eq_of_lt hv (by decide)
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  obtain ⟨k, c, hk, hs⟩ := adjacent hu
  let e := 4 - k * d
  apply incompatible (hl.affine k c e) hs _ (by rw [relabel hk, hv]) (hc.affine hk e)
  intro i h
  have he : v i = d :=
    (by decide : ∀ k d x : ZMod 5, k ≠ 0 → k * x + (4 - k * d) = 4 → x = d) _ _ _ hk h
  exact hd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)

private theorem swapped (hl : LagTests u v) : LagTests v u := by
  exact ⟨fun f hf t => (add_comm _ _).trans (hl.1 f hf t),
    fun t => (add_comm _ _).trans (hl.2 t)⟩

/-- For a pair of exact conductor 25, width at most two on either side forces
all five residues on the opposite side. -/
theorem binary_requires_five {A B : CyclicTime 29 → ℂ}
    (hp : (A, B) ∈ normalizedPairs 25 (CyclicTime 29)) (hc : rowConductor A = 25)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    (hu : IsResidueWord ξ A u) (hv : IsResidueWord ξ B v) :
    (wordWidth u ≤ 2 → wordWidth v = 5) ∧ (wordWidth v ≤ 2 → wordWidth u = 5) := by
  have h := wide_member hp hc hξ hu hv
  have hl := lift_tests hξ hp hu hv
  have hb (x) : wordWidth x ≤ 5 :=
    (occupiedResidues x).card_le_univ.trans_eq (ZMod.card _)
  constructor
  · intro hs
    have hh := no_two_four hl.lags (congruent hl.1.2.1) hs
    have := hb v
    omega
  intro hs
  have hh := no_two_four (swapped hl.lags) (congruent hl.1.1) hs
  have := hb u
  omega

end ConductorDescent.FourBlocks
