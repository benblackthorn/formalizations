import Lake

open System Lake DSL

package conductorDescent where
  leanOptions := #[⟨`autoImplicit, false⟩]
  requiresModuleSystem := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"@"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"

@[default_target] lean_lib ConductorDescent where
  globs := #[`ConductorDescent.+]
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target] lean_lib Solution where moreLeanArgs := #["-DwarningAsError=true"]

lean_lib Challenge

lean_lib Applications.Challenge

lean_lib Applications.Solution where moreLeanArgs := #["-DwarningAsError=true"]

lean_lib Interval.Challenge

@[default_target] lean_lib Interval.Solution where moreLeanArgs := #["-DwarningAsError=true"]

lean_lib ShortSums.Challenge

lean_lib ShortSums.Solution where moreLeanArgs := #["-DwarningAsError=true"]

lean_lib Further.Challenge

lean_lib Further.Solution where moreLeanArgs := #["-DwarningAsError=true"]

lean_lib SmallExamples.Challenge

lean_lib Rectangles.Challenge

lean_lib TwoBlocks.Challenge

lean_lib InRange.Challenge

lean_lib NineteenRows.Challenge

lean_lib NineteenCompanions.Challenge

lean_lib NineteenProfiles.Challenge

lean_lib SmithBounds.Challenge

lean_lib Monomials.Challenge

/-
A single digit interval can take nearly 5 GiB to compile. Give Lake the
large checks in pairs so four concurrent intervals cannot exhaust a 16 GiB
runner. The dependency between pairs belongs to Lake alone. It introduces
no Lean imports and does not change the modules needed by any solution.
-/
open Lean Elab Command in
run_cmd do
  let pairs (label : String) (ns : Name) (files : Array String) : CommandElabM Unit := do
    let mut previous : Array Name := #[]
    for i in [:files.size:2] do
      let batch := Name.mkSimple s!"{label}Batch{i / 2}"
      let id ← `(Lake.DSL.identOrStr| $(mkIdent batch):ident)
      let roots := (files.extract i (i + 2)).map ns.str
      elabCommand (← `(lean_lib $id where
        $(mkIdent `roots):ident := $(quote roots)
        $(mkIdent `needs):ident := $(quote previous) |>.map (fun n => PartialBuildKey.mk (.packageTarget .anonymous n))
        $(mkIdent `moreLeanArgs):ident := #["-DwarningAsError=true"]))
      previous := #[batch]

  let app := `ConductorDescent.Applications
  let blocks (stem : String) (starts : Array Nat) := starts.map fun i => stem ++ toString i
  let stride (stem : String) (start step count : Nat) :=
    blocks stem ((Array.range count).map fun i => start + i * step)

  -- The panel numbers here are the group starts in QuarterLists.
  pairs "Panel" app (#[
    "000", "001", "002", "009", "015", "021", "027", "032", "038", "043", "047",
    "055", "058", "060", "062", "063", "068", "073", "078", "081", "083", "086",
    "093", "095", "097", "102", "103", "104", "111", "118", "121", "123", "126",
    "129", "132", "135", "140", "144", "146", "148", "150", "152", "154", "155",
    "156", "157", "162", "163", "165", "166", "167", "170", "171", "172", "174",
    "176", "177", "178", "179", "180", "181"].map ("QuarterGroup" ++ ·))
  pairs "Sign" app <|
    (#["A", "B", "C"].map ("SignsSecond" ++ ·)) ++
    (#["A", "B", "C", "D", "E", "F", "G", "H"].map ("SignsThird" ++ ·))

  -- The digit intervals, exceptional digits and windows share a search at 29.
  pairs "Digit" app <|
    stride "DigitInterval" 0 32 81 ++ #["DigitSpecial325", "DigitSpecial326",
      "DigitSpecialOrdinary", "DigitSpecialForms1", "DigitSpecialForms2"] ++
    stride "DigitWindow" 1 1 5 ++ stride "SoloRange" 0 16 21 ++
    blocks "RefinementRange"
      #[0, 384, 768, 1152, 1536, 1920, 2304, 2688, 2812, 2814, 2816, 3200, 3584, 3968, 4352, 4736, 5120]

  pairs "Motion" `ConductorDescent.NineMotion.Middle <|
    stride "Batch" 0 9 6 ++
    blocks "Group" #[1, 8187, 13428, 19137, 23438, 26404, 29594, 34537, 39796,
      46128, 52976, 58687, 66110, 77181, 87883, 97636, 108628] ++
    stride "Row" 0 1 183 ++
    blocks "Empty" #[0, 4, 7, 10, 12, 14, 16, 18, 20, 22, 24, 27, 31, 44, 62,
      77, 92, 103, 121, 134, 148, 158, 171]

  -- Each range names a mask and the first row of each block.
  pairs "Mask" app <|
    stride "Folded10At" 68549 25000 3 ++ stride "Folded30At" 29523 7500 6 ++
    stride "Folded31At" 29523 1500 26 ++ stride "Folded50At" 23442 3600 2 ++
    stride "Folded51At" 23442 300 19 ++ stride "Folded52At" 23442 100 56 ++
    stride "Shared06At" 22234 1 2 ++ stride "Shared10At" 1444 675 16 ++
    #["Shared16At1018", "Shared26At924", "Shared26At959"] ++
    stride "Shared30At" 0 45 11 ++ stride "Shared31At" 0 12 39

  -- The interval proof checks disjoint parts of the same finite lists.
  pairs "Echo" `ConductorDescent.Interval <|
    #["One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine"].map ("Echo" ++ ·)
  pairs "Low" app (blocks "LowAt" #[0, 4694, 6537, 10521, 18729, 21894, 23122, 26729, 38058, 42406, 88410])
  let parts (name : String) (all mixed one split : Nat) :=
    stride (name ++ "PositiveAllPart") 1 1 all ++ stride (name ++ "PositiveDoublePart") 1 1 2 ++
    stride (name ++ "PositiveMixedPart") 1 1 mixed ++ stride (name ++ "PositiveOnePart") 1 1 one ++
    stride (name ++ "PositiveSplitPart") 1 1 split
  pairs "Norm" `ConductorDescent.SmallNorm <|
    parts "FibreC" 8 3 3 5 ++ parts "FibreD" 8 2 3 7 ++ parts "SeptD" 18 3 4 4
  pairs "Ternary" `ConductorDescent.SmallNorm (stride "TernaryScan" 0 1 34)
