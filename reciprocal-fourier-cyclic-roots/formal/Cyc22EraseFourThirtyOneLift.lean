module

public import Cyc22EraseFourAddresses
public import Cyc22EraseFourByBranch
public import Cyc22EraseSquareWall
public import Cyc22EraseSquareMatch
public import Cyc22SquareLast

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open scoped BigOperators Classical
open Cyc22.Rect.Grading.Regular

attribute [local irreducible] roster rankTen

/-- Remaining spectral obligations, not a cardinality or an address-order hypothesis. -/
structure PhysicalMasks (ten marks : Finset Point) : Prop where
  positive : ∀ a : Code, emit a ∈ ten
  exhaustive : ∀ p : Point, assignment p = (3, 1) → p ∈ ten → ∃ a : Code, emit a = p
  failure : ∀ a : Code, ((emit a).2ᶜ, freqZeros (emit a).1) ∉ marks

/-- Physical mask conditions on the rank-ten and roster populations. -/
abbrev Physical (q : ℂ) := PhysicalMasks (rankTen q) (roster q)

variable {q : ℂ}

theorem no_moving (hq : IsPrimitiveRoot q 22) (cert : Physical q)
    (p : Fiber q true 3 1) : False := by
  have h := p.val.property
  change p.val.val ∈ (moving q).filter (fun x => wallIndex x = 4) at h
  have hm := (Finset.mem_filter.mp h).1
  have hl := hm
  unfold moving at hl
  have ten := (Finset.mem_filter.mp hl).1
  rw [← ten_address hq] at ten
  obtain ⟨a, e⟩ := cert.exhaustive _ p.property ten
  have bad : (p.val.val.2ᶜ, freqZeros p.val.val.1) ∉ roster q := by
    rw [← e]
    exact cert.failure a
  apply bad
  apply (same_position hq p.val.val.2ᶜ p.val.val.1).mpr
  rw [compl_compl]
  exact hm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
end
