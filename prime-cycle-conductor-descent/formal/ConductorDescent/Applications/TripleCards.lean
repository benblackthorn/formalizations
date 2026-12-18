module

public import ConductorDescent.Applications.TripleShape
public import ConductorDescent.Applications.TripleArc
import Mathlib.Algebra.Field.ZMod

/-!
# Residue masks on additive time

Independent translations in the digit labels simply permute
the row counts. Every occupied mask has one of the permitted
size congruences.
-/

public section

namespace ConductorDescent.Triples

/-- Sites of a digit, written on additive time. -/
@[expose]
def places (u : ResidueWord) (d : ZMod 5) : Part :=
  Finset.univ.filter fun x => u (Multiplicative.ofAdd x) = d

/-- The row congruences with the correcting digit left unspecified. -/
@[expose]
def Congruent (u : ResidueWord) : Prop :=
  ∀ d, 5 ∣ (places u d).card ∨ 5 ∣ (places u d).card + 1

variable {u : ResidueWord} {d k : ZMod 5}

theorem mem_places {x : ZMod 29} : x ∈ places u d ↔ u (Multiplicative.ofAdd x) = d := by
  simp [places]

theorem places_edge (u : ResidueWord) (d e : ZMod 5) (t : ZMod 29) :
    edge (places u d) (places u e) t =
      cross (mask u d) (mask u e) (Multiplicative.ofAdd t) := by
  rw [edge, cross, ← Multiplicative.ofAdd.sum_comp]
  simp only [mask, ink, mem_places, ofAdd_add]

theorem congruent (h : ModularRow u) : Congruent u := by
  intro e
  have he := h e
  rw [← Multiplicative.ofAdd.sum_comp, Finset.sum_boole] at he
  by_cases h₁ : (0 : ZMod 5) = e
  · rw [ite_eq_left h₁, add_comm] at he
    right
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    exact he
  rw [ite_eq_right h₁, zero_add] at he
  exact .inl ((ZMod.natCast_eq_zero_iff _ _).mp he)

theorem places_affine (hk : k ≠ 0) (c d : ZMod 5) (u : ResidueWord) :
    places (affineDigits k c u) (k * d + c) = places u d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext x
  rw [mem_places, affineDigits, mem_places, add_left_inj, mul_right_inj' hk]

theorem Congruent.affine (h : Congruent u) (hk : k ≠ 0) (c : ZMod 5) :
    Congruent (affineDigits k c u) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro e
  let d := (e - c) / k
  have he : k * d + c = e := by rw [show d = _ from rfl, mul_div_cancel₀ _ hk, sub_add_cancel]
  rw [← he, places_affine hk]
  exact h d

theorem Filled.shape (h : Filled u d) (hi : Inside u d) (hc : Congruent u) (hd : d ≠ 0) :
    Shape (places u 0) (places u d) (places u (-d)) := by
  have hs (z : ZMod 5) (hz : Arc d z) : Size (places u z) := by
    obtain ⟨x, hx⟩ := h z hz
    exact ⟨Finset.card_pos.mpr ⟨x.toAdd, mem_places.mpr hx⟩, hc z⟩
  refine ⟨fun x => ?_, hs 0 (.inl rfl), hs d (.inr (.inl rfl)), hs (-d) (.inr (.inr rfl))⟩
  simp only [mem_places]
  exact (by decide : ∀ d x : ZMod 5, d ≠ 0 → Arc d x →
    (x = 0 ∧ x ≠ d ∧ x ≠ -d) ∨ (x ≠ 0 ∧ x = d ∧ x ≠ -d) ∨
    (x ≠ 0 ∧ x ≠ d ∧ x = -d)) _ _ hd (hi _)

end ConductorDescent.Triples
