module

public import Cyc22EraseLiveTernTop

public section

open Cyc22.Shared93 renaming cyclic → full_turn

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer)

variable {q : ℂ} {X Y : Finset G}

/-- Equality of key sums on the odd layer and complementary even layer. -/
abbrev Agree (Y : Finset G) := keySum (layer Y true) = keySum (layer Yᶜ false)

theorem offset (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (row : (layer X true).card = 5) (col : (layer Y true).card = 4) :
    Agree Y ∨ ∃ s t : Key → Key, OnRow X s t ∧ Low 4 t ∧ mu t 7 = 0 := by
  obtain ⟨cx,cy,_,h,w,line⟩ := src
  have long : (layer Y false).card = 7 := by
    have total : Y.card = (layer Y false).card + (layer Y true).card :=
      Split.other_bit Y false
    rw [cy,col] at total
    exact Nat.add_right_cancel (show (layer Y false).card + 4 = 7 + 4 from total.symm)
  have ne : q^12 ≠ 1 := fun zero =>
    (by decide : ¬ ((22 : ℕ) ∣ 12)) ((hq.pow_eq_one_iff_dvd 12).mp zero)
  obtain ⟨f,g,sh⟩ := jet (full_turn hq) ne (lit hq cx line)
  have ls := low_signal hq line sh.plain false 7 long
  have lt := low_signal hq line sh.plain true 4 col
  have ts := tilt_signal hq line sh false 7 long
  have tt := tilt_signal hq line sh true 4 col
  obtain ⟨lp,lm⟩ := carried hq line sh.plain.mark
  obtain ⟨up,um⟩ := carried hq line sh.next
  have contact := contact_of_modes ls lt lp lm (by
    obtain ⟨⟨b,x⟩,nz⟩ := sh.plain.detects
    refine ⟨x,?_⟩
    cases b
    · exact Or.inl nz
    · exact Or.inr nz)
  by_cases drop : mu (fun x => f (pairWave q w (true,x))) 7 = 0
  · exact Or.inr ⟨_,_,contact,lt,drop⟩
  left
  have west : (layer Xᶜ false).card = 5 := ((size_eleven cx).2.2 true).trans row
  have east : (layer Xᶜ true).card = 6 := by
    rw [bit_compl]
    have sz := over_compl _ 5 row
    exact Nat.add_right_cancel (show ((layer X true)ᶜ).card + 5 = 6 + 5 from sz)
  have z := means west east contact up um ls lt ts tt drop
  unfold Agree
  erw [bit_compl,(complementary (layer Y false)).1]
  calc
    _ = (keySum (layer Y false) + keySum (layer Y true)) - keySum (layer Y false) := by ring
    _ = _ := by rw [z,zero_sub]

theorem meeting (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (row : (layer X true).card = 5) (col : (layer Y true).card = 4)
    (wide : (Split.paired X).card = 3) : Agree Y := by
  rcases offset hq src row col with yes|⟨s,t,hit,lo,drop⟩
  · exact yes
  exact (seventh src.1 wide lo hit drop).elim

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
