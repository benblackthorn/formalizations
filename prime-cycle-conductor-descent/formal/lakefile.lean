import Lake

open System Lake DSL

package conductorDescent where
  leanOptions := #[⟨`autoImplicit, false⟩]
  requiresModuleSystem := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"@"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"

-- A library glob assigns every file to the enclosing library. Look up
-- each module just as Lake does for an import, so a whole-project build
-- uses the same batches and cached results as a single proof.
library_facet orderedModules lib : Unit := do
  let mut jobs := Job.nil
  for file in ← lib.getModuleArray do
    let some mod := lib.pkg.findModule? file.name | error s!"unknown module {file.name}"
    jobs := jobs.mix (← mod.irArts.fetch)
  return jobs

@[default_target] lean_lib ConductorDescent where
  globs := #[`ConductorDescent.+]
  defaultFacets := #[LeanLib.facetKind ++ `orderedModules]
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
Some finite checks can use most of the memory of a 16 GiB runner.
Lake's `needs` orders small batches without adding Lean imports or
changing any solution's sources. Independent files run in parallel.
Each large file gets one worker. At orders 24 and 29, elaborate the
long lists of kernel checks in each file sequentially as well.
-/
open Lean Elab Command in
run_cmd do
  let schedule (label : String) (ns : Name) (batches : Array (Array String)) : CommandElabM Unit := do
    let mut previous : Array Name := #[]
    for i in [:batches.size] do
      let batch := Name.mkSimple s!"{label}Batch{i}"
      let id ← `(Lake.DSL.identOrStr| $(mkIdent batch):ident)
      let roots := batches[i]!.map ns.str
      let options := if #["Panel", "Odd", "Sign", "Digit"].contains label then
          #["-j1", "-DElab.async=false", "-DwarningAsError=true"]
        else #["-j1", "-DwarningAsError=true"]
      elabCommand (← `(lean_lib $id where
        $(mkIdent `roots):ident := $(quote roots)
        $(mkIdent `needs):ident := $(quote previous) |>.map (fun n => PartialBuildKey.mk (.packageTarget .anonymous n))
        $(mkIdent `moreLeanArgs):ident := $(quote options)))
      previous := #[batch]

  let inPairs (files : Array String) :=
    (Array.range ((files.size + 1) / 2)).map fun i => files.extract (2 * i) (2 * i + 2)
  let pairs (label : String) (ns : Name) (files : Array String) :=
    schedule label ns (inPairs files)
  let app := `ConductorDescent.Applications
  let blocks (stem : String) (starts : Array Nat) := starts.map fun i => stem ++ toString i
  let stride (stem : String) (start step count : Nat) :=
    blocks stem ((Array.range count).map fun i => start + i * step)

  -- Some panel groups in QuarterLists have separate plans and blocks.
  -- Each plan checks many receipts. Elaborate these sequentially within
  -- each file so the kernel does not hold several checks in memory.
  let panel (i : String) :=
    let count := match i with
      | "000" | "177" => 4
      | "179" => 19
      | "001" | "103" | "155" | "156" | "165" | "166" => 1
      | _ => 0
    let plan := if (count > 0 && i != "000") || i == "181" then #["QuarterPlan" ++ i] else #[]
    let parts := (Array.range count).map fun k =>
      "QuarterPart" ++ i ++ "Block" ++ (if k < 9 then "0" else "") ++ toString (k + 1)
    plan ++ parts ++ #["QuarterGroup" ++ i]
  pairs "Panel" app (#[
    "000", "001", "002", "009", "015", "021", "027", "032", "038", "043", "047",
    "055", "058", "060", "062", "063", "068", "073", "078", "081", "083", "086",
    "093", "095", "097", "102", "103", "104", "111", "118", "121", "123", "126",
    "129", "132", "135", "140", "144", "146", "148", "150", "152", "154", "155",
    "156", "157", "162", "163", "165", "166", "167", "170", "171", "172", "174",
    "176", "177", "178", "179", "180", "181"].flatMap panel)
  pairs "Odd" `ConductorDescent.Census24 #[
    "OddQuarterThreeA", "OddQuarterThreeB", "OddQuarterThreeC", "OddQuarterSevenA",
    "OddEighthThreeA", "OddEighthThreeB", "OddEighthThreeC", "OddEighthThreeD"]
  pairs "Sign" app <|
    (#["A", "B", "C"].map ("SignsSecond" ++ ·)) ++
    (#["A", "B", "C", "D", "E", "F", "G", "H"].map ("SignsThird" ++ ·))

  -- The digit intervals, exceptional digits and windows share a search at 29.
  let digits := stride "DigitInterval" 0 32 81 ++ #["DigitSpecial325", "DigitSpecial326",
    "DigitSpecialOrdinary", "DigitSpecialForms1", "DigitSpecialForms2"]
  let windows := stride "DigitWindow" 1 1 5
  -- Pair a large range with a smaller refinement. Two large ranges
  -- together leave too little room on a four-core runner.
  let refinements := blocks "RefinementRange"
    #[0, 384, 768, 1152, 1536, 1920, 2304, 2688, 2812, 2814, 2816, 3200, 3584, 3968, 4352, 4736, 5120]
  let ranges := (stride "SoloRange" 0 16 21).mapIdx fun i name =>
    match refinements[i]? with
    | some small => #[name, small]
    | none => #[name]
  schedule "Digit" app (inPairs digits ++ windows.map (fun w => #[w]) ++ ranges)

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
