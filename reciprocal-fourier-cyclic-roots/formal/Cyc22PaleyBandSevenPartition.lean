module

public import Cyc22PaleyBandSevenRemainder
public import Cyc22SquareKeys
import Cyc22PaleyBandSevenTally
import Cyc22PaleyBandSevenDirection
import Cyc22SquareFullCounts
import Cyc22SquareIncidence
import Cyc22SquareNullity
import Cyc22SquareLossBudget
import Mathlib.Data.Finset.Card

/-!
# The two directed tight slices at width seven

The disjoint split needs no numerical hypothesis. The weight below still
takes both literal filtered cardinalities as independent hypotheses.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem remaining_majority {q : C22ProjectiveRoot} {T : Masks} (h : T ∈ remaining q) :
    majority T.1 = 5 ∨ majority T.1 = 6 := by
  unfold remaining at h
  obtain ⟨ht, hv⟩ := Finset.mem_filter.mp h
  unfold tight at ht
  have hp := (Finset.mem_filter.mp ht).1
  have hd := (direction hp).1.mp hv
  unfold positiveSites at hp
  obtain ⟨hs, hf, hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu, hw⟩ := mem_shape.mp hs
  have hc := key_total T.2
  have hx := key_majority T.2
  have h₀ := Nat.le_max_left (keys T.2 0).card (keys T.2 1).card
  have h₁ := Nat.le_max_right (keys T.2 0).card (keys T.2 1).card
  have hr := (positive_bounds (q := q) (U := T.1) (V := T.2)
    (by omega) hf hl).2.1
  simp only [loss_sites] at hl
  omega

theorem seven_remaining_partition (q : C22ProjectiveRoot) :
    (remaining q).card =
      ((remaining q).filter fun T => majority T.1 = 5).card +
      ((remaining q).filter fun T => majority T.1 = 6).card := by
  classical
  let x := (remaining q).filter fun T => majority T.1 = 5
  let y := (remaining q).filter fun T => majority T.1 = 6
  have he : x ∪ y = remaining q := by
    apply Finset.ext
    intro T
    simp only [x, y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases remaining_majority h with h₅ | h₆
      · exact Or.inl ⟨h, h₅⟩
      · exact Or.inr ⟨h, h₆⟩
  have hd : Disjoint x y := by
    apply Finset.disjoint_left.mpr
    intro T hx hy
    have h₅ : majority T.1 = 5 := (Finset.mem_filter.mp hx).2
    have h₆ : majority T.1 = 6 := (Finset.mem_filter.mp hy).2
    omega
  have h := Finset.card_union_of_disjoint hd
  rw [he] at h
  exact h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven
