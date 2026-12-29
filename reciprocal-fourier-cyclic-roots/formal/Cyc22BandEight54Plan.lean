module

public import Cyc22BandEight54Projection

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators

noncomputable section

local notation "F₁₁" => ZMod 11
local notation "R₉" => ZMod 99991

/-- A proposal is not a proof. All 55 long entries and all 24 short
entries of the needed product are checked against the original bank.
Lookup is consulted only at a zero projected determinant, and must
recover the same column, short row and entire long row there. -/
structure Plan where
  /-- Matrix used to project the eight-entry words. -/
  transform : ProjectionMatrix
  /-- Stored projected rows indexed by field residues. -/
  projected : ProjectionRows
  /-- Map from long row indices to candidate address slots. -/
  lookup : Fin 462 → Fin 302

namespace Plan

/-- Agreement of the transformed long word with the stored projected row. -/
@[expose] def longOK (p : Plan) (k : Fin 96) (x : Fin 11) : Prop :=
  ∀ j, projectedLong k p.transform (x.val : F₁₁) j = p.projected (x.val : F₁₁) j

/-- Required projected coordinates for a short word. -/
@[expose] def shortOK (p : Plan) (k : Fin 96) (s : Fin 2) (i : Fin 3) : Prop :=
  (∀ j : Fin 5, projectedShort k s p.transform i (Fin.castAdd 3 j) = 0) ∧
  (∀ j : Fin 3, projectedShort k s p.transform i (Fin.natAdd 5 j) = if i = j then 1 else 0)

/-- Lookup check for each vanishing projected determinant in an eleven-row block. -/
@[expose] def blockOK (p : Plan) (k : Fin 96) (s : Fin 2) (b : Fin 42) : Prop :=
  ∀ j : Fin 11,
    let r := NoHole64.FullSigned.rowSlot b j
    detFive (smallBank p.projected r) = 0 → address (p.lookup r) = (k,s,r)

theorem certifies (p : Plan) (k : Fin 96) (s : Fin 2)
    (full : ∀ x, p.longOK k x)
    (tail : ∀ i, p.shortOK k s i)
    (ok : ∀ b, p.blockOK k s b)
    (r : Fin 462) (hz : (bank (88737 : R₉) (rows s r) (columns k)).det = 0) :
    Has k s r := by
  have hl : ∀ x j, projectedLong k p.transform x j = p.projected x j := by
    intro x
    have h := full ⟨x.val,x.val_lt⟩
    simpa only [longOK,ZMod.natCast_zmod_val] using h
  have h := project_zero k s r p.transform p.projected hl
    (fun i => (tail i).1) (fun i => (tail i).2) hz
  have cover : ∀ q, detFive (smallBank p.projected q) = 0 →
      address (p.lookup q) = (k,s,q) :=
    NoHole64.FullSigned.rowBlocks (fun b => ok b)
  exact ⟨p.lookup r,cover r ((detFive_eq _).trans h)⟩

end Plan

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
