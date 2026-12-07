/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.FirstSetupCode
public import HadamardCount.Listing.Machine.Code.EliminationCode
public import HadamardCount.Listing.Machine.Code.SecondSetupCode
public import HadamardCount.Listing.Machine.Code.PivotCopyCode
public import HadamardCount.Listing.Machine.Code.SearchCode
public import HadamardCount.Listing.Machine.Code.Leaf

/-!
# The listing program for the machine

The eight blocks form one instruction list. Their lengths determine the absolute entry
addresses. The last instruction of each block halts or jumps.
-/

public section

namespace HadamardCount.Listing.Machine
namespace Code

/-- Start address of the first-setup block in `listingProgram`. -/
abbrev firstSetupAt : ℕ := 0
/-- Start address of the elimination block in `listingProgram`. -/
abbrev eliminationAt : ℕ := firstSetupAt + (FirstSetup.code 0 0).length
/-- Start address of the full-search second-setup block in `listingProgram`. -/
abbrev fullSetupAt : ℕ := eliminationAt + (Elimination.code 0 0 0).length
/-- Start address of the pivot-search second-setup block in `listingProgram`. -/
abbrev pivotSetupAt : ℕ := fullSetupAt + (SecondSetup.code 0 0 (inp 0) 4 .loadInput).length
/-- Start address of the pivot-Gram copy block in `listingProgram`. -/
abbrev pivotCopyAt : ℕ :=
  pivotSetupAt + (SecondSetup.code 0 0 (reg Reg.rank) pivotGramBase .load).length
/-- Start address of the full-search block in `listingProgram`. -/
abbrev fullSearchAt : ℕ := pivotCopyAt + (PivotCopy.code 0 0).length
/-- Start address of the pivot-search block in `listingProgram`. -/
abbrev pivotSearchAt : ℕ := fullSearchAt + (Search.fullCode 0).length
/-- Start address of the pivot leaf-check block in `listingProgram`. -/
abbrev leafAt : ℕ := pivotSearchAt + (Search.pivotCode 0 0).length

/-- The first setup at its place in the listing program. -/
@[expose] def firstSetupBlock : Program := FirstSetup.code firstSetupAt eliminationAt

/-- Elimination and its certificate at their place in the listing program. -/
@[expose] def eliminationBlock : Program := Elimination.code eliminationAt pivotCopyAt fullSetupAt

/-- The second setup of the full search at its place in the listing program. -/
@[expose] def fullSetupBlock : Program :=
  SecondSetup.code fullSetupAt fullSearchAt (inp 0) 4 .loadInput

/-- The second setup of the pivot search at its place in the listing program. -/
@[expose] def pivotSetupBlock : Program :=
  SecondSetup.code pivotSetupAt pivotSearchAt (reg Reg.rank) pivotGramBase .load

/-- The pivot Gram copy at its place in the listing program. -/
@[expose] def pivotCopyBlock : Program := PivotCopy.code pivotCopyAt pivotSetupAt

/-- The full search at its place in the listing program. -/
@[expose] def fullSearchBlock : Program := Search.fullCode fullSearchAt

/-- The pivot search at its place in the listing program. -/
@[expose] def pivotSearchBlock : Program := Search.pivotCode pivotSearchAt leafAt

/-- The leaf check at its place in the listing program. -/
@[expose] def leafBlock : Program :=
  Leaf.code leafAt (Search.returnToParent (pivotSearchAt + Search.pivotStart.length))

end Code

open Code in
/-- The program R of Theorem 5.1. -/
@[expose] def listingProgram : Program :=
  firstSetupBlock ++ eliminationBlock ++ fullSetupBlock ++ pivotSetupBlock ++ pivotCopyBlock ++
    fullSearchBlock ++ pivotSearchBlock ++ leafBlock

end HadamardCount.Listing.Machine
