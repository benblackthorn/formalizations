module

public import Cyc22PaleyBandSevenSingleLineStraight
public import Cyc22PaleyBandSevenSingleLineGap
public import Cyc22PaleyBandSevenSingleLineFifth
public import Cyc22PaleyBandSevenSingleLineSixth

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Coefficient sequence selected by the frame kind. -/
@[expose] def tape : Parity.Kind → Tape
  | .straight => lineStraight
  | .gap => lineGap
  | .fifth => lineFifth
  | .sixth => lineSixth

theorem certifies (t : Parity.Kind) : Certified (tape t) := by
  cases t
  · exact certify_straight
  · exact certify_gap
  · exact certify_fifth
  · exact certify_sixth

/-- Index at one of the four sites of the normalized frame. -/
abbrev Blank (t : Parity.Kind) (n : ℕ) :=
  n = 0 ∨ n = 1 ∨ n = t.u ∨ n = t.v

theorem blank_read (t : Parity.Kind) (a : ℂ) {n : ℕ} (h : Blank t n) :
    n < 11 ∧ readAt (tape t) a n = 0 := by
  rcases h with rfl|rfl|rfl|rfl <;> cases t <;>
    norm_num [Parity.Kind.u,Parity.Kind.v,readAt,speak,tape,lineStraight,lineGap,
      lineFifth,lineSixth]

theorem present_read (t : Parity.Kind) (a : ℂ) :
    ∃ n : ℕ, n < 5 ∧ readAt (tape t) a n ≠ 0 := by
  cases t
  · exact ⟨4,by decide,by norm_num [readAt,speak,tape,lineStraight]⟩
  · exact ⟨2,by decide,by norm_num [readAt,speak,tape,lineGap]⟩
  · exact ⟨4,by decide,by norm_num [readAt,speak,tape,lineFifth]⟩
  · exact ⟨4,by decide,by norm_num [readAt,speak,tape,lineSixth]⟩

/-- Negative center of the standard frame of a given kind. -/
@[expose] def origin (t : Parity.Kind) := -Parity.centre t.frame.points

/-- Frame origin shifted by a natural index in the field. -/
@[expose] def halfSlot (t : Parity.Kind) (n : ℕ) := origin t + (n : F)

theorem blank_iff (t : Parity.Kind) (x : F) :
    x ∈ (panel t).points ↔ ∃ n, Blank t n ∧ halfSlot t n = x := by
  rw [panel,Parity.Panel.points_move]
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rw [Parity.Panel.mem] at hz
    change z = 0 ∨ z = 1 ∨ z = (t.u : F) ∨ z = (t.v : F) at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨0,.inl rfl,by simp only [halfSlot,origin,Nat.cast_zero,one_mul]⟩
    · exact ⟨1,.inr (.inl rfl),by simp only [halfSlot,origin,Nat.cast_one,one_mul]⟩
    · exact ⟨t.u,.inr (.inr (.inl rfl)),by simp only [halfSlot,origin,one_mul]⟩
    · exact ⟨t.v,.inr (.inr (.inr rfl)),by simp only [halfSlot,origin,one_mul]⟩
  · rintro ⟨n,hn,rfl⟩
    refine Finset.mem_image.mpr ⟨n,?_,by rw [one_mul]; rfl⟩
    rw [Parity.Panel.mem]
    change (n : F) = 0 ∨ (n : F) = 1 ∨ (n : F) = t.u ∨ (n : F) = t.v
    rcases hn with rfl|rfl|rfl|rfl <;> simp

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
