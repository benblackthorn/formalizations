module

public import ConductorDescent.Applications.BinaryIndicator

/-!
# Indicator spectra for full and punctured blocks

A punctured block has size four modulo five. Its complement has size
zero modulo five. Their nonprincipal transforms are negatives of one
another, so neither vanishes.
-/

public section

namespace ConductorDescent

open BinaryOverlap

/-- A nonempty proper block, with at most the one correction removed. -/
@[expose]
def BlockSize (S : Finset (ZMod 29)) : Prop :=
  0 < S.card ∧ S.card < 29 ∧ (5 ∣ S.card ∨ 5 ∣ S.card + 1)

theorem BlockSize.spectrum {K : Type*} [Field K] [CharP K 5] {ω : K}
    {S : Finset (ZMod 29)} (hs : BlockSize S) (hω : IsPrimitiveRoot ω 29) :
    ∑ x ∈ S, ω ^ x.val ≠ 0 := by
  obtain ⟨hp, hl, hm | hm⟩ := hs
  · exact binary_indicator_nonzero hω hm hp hl
  have hc : Sᶜ.card = 29 - S.card := by rw [Finset.card_compl, ZMod.card]
  have hn := binary_indicator_nonzero hω (S := Sᶜ) (by omega) (by omega) (by omega)
  have ht : (∑ x : ZMod 29, ω ^ x.val) = 0 := by
    simpa only [mul_one, χ, ite_eq_right (by decide : (1 : ZMod 29) ≠ 0)] using
      orthogonal hω 1
  intro hz
  rw [← Finset.sum_add_sum_compl S, hz, zero_add] at ht
  exact hn ht

end ConductorDescent
