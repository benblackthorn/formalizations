module

public import Cyc22EraseLiveProper
public import Cyc22EraseLiveMeans
public import Cyc22EraseLiveExchange

public section

open Cyc22.Shared93 renaming cyclic → full_turn

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (tag layer in_layer width)

variable {q : ℂ} {X Y : Finset G} {h w : G → ℂ}

theorem carried (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w) {f : ℂ → Key}
    (m : Mark (lattice (q^12) (pairWave q w)) f) :
    Carried (layer Xᶜ false) (fun x => f (pairWave q w (false,x)) + f (pairWave q w (true,x))) ∧
    Carried (layer Xᶜ true) (fun x => f (pairWave q w (false,x)) - f (pairWave q w (true,x))) := by
  have outside (b : Bool) (x : Key) (off : x ∉ layer Xᶜ b) :
      wave q w (tag b x) = 0 := by
    by_contra bad
    exact off ((in_layer Xᶜ b x).mpr ((line.2.2.2 _).mp bad))
  have mem (b : Bool) (x : Key) : pairWave q w (b,x) ∈ lattice (q^12) (pairWave q w) :=
    basic _ _ _
  constructor
  · intro x off
    have e := outside false x off
    rw [signal hq w false x] at e
    change pairWave q w (false,x) + 1 * pairWave q w (true,x) = 0 at e
    rw [one_mul] at e
    dsimp only
    rw [← m.add (mem false x) (mem true x),e,m.zero]
  · intro x off
    have e := outside true x off
    rw [signal hq w true x] at e
    change pairWave q w (false,x) + -1 * pairWave q w (true,x) = 0 at e
    rw [neg_one_mul,← sub_eq_add_neg] at e
    dsimp only
    rw [← m.sub (mem false x) (mem true x),e,m.zero]

theorem paired_keys (M : Finset Key) :
    layer (rows M)ᶜ false = insert 1 M ∧
    layer (rows M)ᶜ true = (insert 0 M)ᶜ := by
  constructor
  · ext x
    erw [in_layer, Finset.mem_compl, rows_at]
    exact not_not
  · ext x
    erw [in_layer, Finset.mem_compl, rows_at]
    exact Finset.mem_compl.symm

theorem equal_centres (hq : IsPrimitiveRoot q 22) {M : Finset Key} (shape : Other M)
    (src : Live q (rows M) Y) (col : (layer Y true).card = 4) :
    keySum (layer Y true) = keySum (layer Yᶜ false) := by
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
  obtain ⟨west,east⟩ := paired_keys M
  rw [west] at lp up
  rw [east] at lm um
  have contact := contact_of_modes ls lt lp lm (by
    obtain ⟨⟨b,x⟩,nz⟩ := sh.plain.detects
    refine ⟨x,?_⟩
    cases b
    · exact Or.inl nz
    · exact Or.inr nz)
  have cards : (insert 1 M).card = 5 ∧ ((insert 0 M)ᶜ).card = 6 := by
    rcases shape with rfl|rfl|rfl|rfl|rfl <;> decide
  have z := means cards.1 cards.2 contact up um ls lt ts tt (at_selected shape lt contact)
  erw [bit_compl,(complementary (layer Y false)).1]
  calc
    _ = (keySum (layer Y false) + keySum (layer Y true)) - keySum (layer Y false) := by ring
    _ = _ := by rw [z,zero_sub]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
