module

public import ConductorDescent.Applications.CoverLarge
public import ConductorDescent.Applications.CoverChecked
import ConductorDescent.Applications.CoverPath
import ConductorDescent.Applications.SharedTriple

/-!
# Exclusion for normalized tables

Use the same triple in both rows to choose the upper mask.
The search excludes both the indicated lower mask and all
the required large subsets in the complementary case.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

/-- The small mask is either the actual lower mask or a subset of
the unused differences of the actual table. -/
@[expose]
def OptionAt (S T : Finset (ZMod 29)) : Prop :=
  Partner S T ∨ ∃ V ⊆ (differenceSet S T)ᶜ, V.card = 24 - T.card ∧ Partner S V

variable {S T : Finset (ZMod 29)} {z : ZMod 29}

theorem common (hz : Normal z) (hs : S.card = 5) (ht : Short T.card)
    (hc : (differenceSet S T).card ≤ 5 + T.card)
    (hS : {0, 1, z} ⊆ S) (hT : {0, 1, z} ⊆ T) : ¬OptionAt S T := by
  obtain ⟨x, y, hx, hy, ho, rfl⟩ := extend_pair hz hS hs
  have ha := checked hz ht y.val (Nat.zero_le _) y.val_lt (not_used hy) x.val ho (not_used hx)
  have hb := corners_exact z x y
  rw [start, decide_eq_false (prune hb hT hc), Bool.false_or] at ha
  obtain ⟨B, M, h₁, h₂, h₃, h₄⟩ := follow hc ha (initial z) hb hT (Subset.refl _)
    (by rw [card_sdiff_of_subset hT, triple_size hz]) (fun i _ => i.val_lt)
  unfold Short at ht
  rintro (hp | ⟨V, hv, he, hp⟩)
  · rw [acceptable h₁ hs (by omega) hp] at h₃
    contradiction
  exact missed (outside h₂) hs hv he (by omega) h₄ hp

end ConductorDescent.ThinProducts
