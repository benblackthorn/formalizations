module

public import ConductorDescent.Applications.UnequalWindow

/-!
# The affine frame and its two signed supports

Separate the sites common to the two masks at label two.
Only the remaining sites appear in their difference.
-/

public section

namespace ConductorDescent.Unequal

open Triples
open Progression (Coeffs)

/-- Data for the affine test with distinct masks at two. -/
structure Frame (A X Z : Part) (u v : Coeffs) : Prop where
  anchor : A.card = 5
  size : X.card = 5 ∨ X.card = 10 ∨ X.card = 15
  right : Z.card = 5
  first : Disjoint A X
  second : Disjoint A Z
  unequal : X ≠ Z
  skew : ∀ t, Twin.delta (ink A) (ink X - ink Z) t = 0
  test : Test A X Z u v (24 - X.card)

variable {A X Z : Part} {u v : Coeffs}

theorem split (X Z : Part) : X \ Z ∪ X ∩ Z = X ∧ Z \ X ∪ X ∩ Z = Z := by
  constructor <;> ext j <;> simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] <;>
    tauto

theorem Frame.difference (h : Frame A X Z u v) : Difference A (X \ Z) (Z \ X) := by
  constructor
  · exact h.first.mono_right Finset.sdiff_subset
  · exact h.second.mono_right Finset.sdiff_subset
  · simp only [Finset.disjoint_left, Finset.mem_sdiff]
    exact fun _ hl hr => hl.2 hr.1
  · have hl := Finset.card_sdiff_add_card_inter X Z
    have hr := Finset.card_sdiff_add_card_inter Z X
    rw [Finset.inter_comm] at hr
    have hm := h.size
    have hn := h.right
    have he : 0 < (X \ Z).card := by
      by_contra! hx
      have hf : X \ Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hg : Z \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      have hs := split X Z
      rw [hf, hg, Finset.empty_union] at hs
      exact h.unequal (hs.1.symm.trans hs.2)
    unfold Fits
    omega
  intro t
  have he : ink (X \ Z) - ink (Z \ X) = ink X - ink Z := by
    funext i
    by_cases hx : i ∈ X <;> by_cases hz : i ∈ Z <;> simp [ink, hx, hz]
  rw [he, h.skew]

theorem Frame.common (h : Frame A X Z u v) :
    X ∩ Z ⊆ (A ∪ X \ Z ∪ Z \ X)ᶜ := by
  intro i hi
  obtain ⟨hx, hz⟩ := Finset.mem_inter.mp hi
  have ha := Finset.disjoint_right.mp h.first hx
  simp [hx, hz, ha]

theorem Frame.capacity (h : Frame A X Z u v) :
    (A ∪ X \ Z ∪ Z \ X)ᶜ.card = 24 - (X \ Z).card - (Z \ X).card := by
  have g := h.difference
  have he := Finset.disjoint_union_left.mpr ⟨g.second, g.separate⟩
  rw [Finset.card_compl, Finset.card_union_of_disjoint he,
    Finset.card_union_of_disjoint g.first, h.anchor, ZMod.card]
  omega

end ConductorDescent.Unequal
