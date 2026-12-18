module

public import ConductorDescent.Applications.DifferenceCounts

/-!
# Reflecting the two ends of a product

Reflect both positions by subtracting them from a common
residue and interchange the endpoints. This operation preserves
the directed difference and is an involution.
-/

public section

namespace ConductorDescent

/-- Reflection with a prescribed sum of conjugate positions. -/
@[expose]
def reflectedMask (h : ZMod 29) (S : Finset (ZMod 29)) : Finset (ZMod 29) :=
  S.image fun x => h - x

theorem reflected_size (h : ZMod 29) (S : Finset (ZMod 29)) :
    (reflectedMask h S).card = S.card :=
  Finset.card_image_of_injective _ sub_right_injective

theorem reflect_table (h : ZMod 29) (S T : Finset (ZMod 29)) (d : ZMod 29) :
    differenceCount (reflectedMask h T) (reflectedMask h S) d = differenceCount S T d := by
  symm
  unfold differenceCount
  apply Finset.card_bij (fun z _ => (h - z.2, h - z.1))
  · intro z hz
    obtain ⟨⟨hs, ht⟩, he⟩ := mem_differenceFibre.mp hz
    exact mem_differenceFibre.mpr ⟨⟨Finset.mem_image_of_mem _ ht,
      Finset.mem_image_of_mem _ hs⟩, by simpa only [sub_sub_sub_cancel_left] using he⟩
  · intro x _ y _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact Prod.ext (sub_right_injective h₂) (sub_right_injective h₁)
  · rintro ⟨x, y⟩ hz
    obtain ⟨⟨ht, hs⟩, he⟩ := mem_differenceFibre.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(b, a), mem_differenceFibre.mpr ⟨⟨hb, ha⟩, ?_⟩, rfl⟩
    simpa only [sub_sub_sub_cancel_left] using he

end ConductorDescent
