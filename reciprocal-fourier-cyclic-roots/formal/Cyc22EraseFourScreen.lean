module

public import Cyc22EraseFourPermutation

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- The common key and first exclusive key have been fixed at 0,1.
Four free field coordinates remain; the last is forced by the mean. -/
@[expose] def missing (x y a b : F) := 1+x+y-a-b

/-- Exclusion of collisions for ordered separated triples with the first label fixed. -/
abbrev TestH (x : F) : Prop :=
  x ≠ 0 → x ≠ 1 → ∀ y : F, ord x < ord y → y ≠ 0 → y ≠ 1 →
    ∀ a : F, Away x y a → ∀ b : F, ord a < ord b → Away x y b →
      ord b < ord (missing x y a b) → Away x y (missing x y a b) →
        ¬ Bad (tags 1 x y) (tags a b (missing x y a b))

/-- Classification of zero-mass quadruples at a fixed smallest key. -/
abbrev TestM (r : Key) : Prop :=
  1 < r → ∀ s : Key, r < s → ∀ t : Key, s < t → ∀ u : Key, t < u →
    (tally r s t u).mass = 0 →
      Kept r s t u ∨ ((tally r s t u).shift ≠ 0 ∧
        (Specific (tally r s t u) ∨ Specific (mirror (tally r s t u))))

theorem fails_at {x y a b d : F} (t : TestH x) (xy : ord x < ord y)
    (ab : ord a < ord b) (bd : ord b < ord d) (h : Failure x y a b d) : False := by
  obtain ⟨⟨nx,hx,ny,hy,_,ha,hb,hd,_,_,_⟩,s,bad⟩ := h
  have e : missing x y a b = d := by unfold missing; rw [s]; ring
  have f := t nx hx y xy ny hy a ha b ab hb
  rw [e] at f
  exact f bd hd bad

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
