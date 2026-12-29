module

public import Cyc22PaleyEightNoSpareFourPositive
public import Cyc22SevenThreeSlices
import Cyc22PaleyEightNoSparePhysical
import Cyc22SevenBalancedLive

/-!
# The two exact positive filters with disjoint balanced rows

Only the two-repeat exclusion is an input to this split; balanced-row
nondeletion uses the original signed no-spare theorem.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton

variable (q : C22ProjectiveRoot)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.EightField.NoSpare.FourCut
  (slice)

/-- Count the positive filter before subtracting any deletion family. -/
@[expose] noncomputable def zeroSeven := @slice

/-- The three repeated column residues are part of this second filter. -/
@[expose] noncomputable def zeroSix : Finset Masks :=
  (positiveSites q 8 9).filter
    (fun p => majority p.1 = 4 ∧ doubles p.1 = 0 ∧ majority p.2 = 6 ∧ doubles p.2 = 3)

/-- Exclusion of two doubled column keys for distinct balanced rows and majority six. -/
abbrev NoSixTwo : Prop :=
  ∀ {U V : Shore}, (U,V) ∈ positiveSites q 8 9 →
    majority U = 4 → doubles U = 0 → majority V = 6 → doubles V ≠ 2

theorem zero_disjoint : Disjoint (zeroSeven q) (zeroSix q) := by
  rw [Finset.disjoint_left]
  intro p h₇ h₆
  rw [zeroSeven, Finset.mem_filter] at h₇
  rw [zeroSix, Finset.mem_filter] at h₆
  exact (show (7 : ℕ) ≠ 6 by decide) (h₇.2.2.2.symm.trans h₆.2.2.2.1)

/-- In the forward direction we use the two-repeat exclusion.
The converse needs actual nondeletion for each of the two filters. -/
theorem zero_split (miss : NoSixTwo q) :
    balancedZero q = zeroSeven q ∪ zeroSix q := by
  apply Finset.ext
  rintro ⟨U,V⟩
  simp only [balancedZero, zeroSeven, zeroSix, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨h, hm, hu⟩
    have p := (Finset.mem_sdiff.mp h).1
    rcases EightField.NoSpare.disjoint_row_profiles p hu with
      ⟨_, hn, _⟩ | ⟨_, hn, hv⟩
    · exact .inl ⟨p, hm, hu, hn⟩
    · exact .inr ⟨p, hm, hu, hn, hv.resolve_left (miss p hm hu hn)⟩
  · rintro (⟨p, hm, hu, _⟩ | ⟨p, hm, hu, _, _⟩)
    · exact ⟨Finset.mem_sdiff.mpr
        ⟨p, four_live p hm⟩, hm, hu⟩
    · exact ⟨Finset.mem_sdiff.mpr ⟨p, four_live p hm⟩, hm, hu⟩

theorem zero_card (miss : NoSixTwo q) :
    (balancedZero q).card = (zeroSeven q).card + (zeroSix q).card := by
  rw [zero_split q miss, Finset.card_union_of_disjoint (zero_disjoint q)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
