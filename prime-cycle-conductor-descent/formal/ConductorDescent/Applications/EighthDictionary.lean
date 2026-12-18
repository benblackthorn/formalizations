module

public import ConductorDescent.Applications.QuarterCoefficients

/-!
# A short list of possible scores

The same score set occurs for many of the six-digit
histograms. Give those histograms the same number. A
representative supplies the proposed set, while inclusion
will be checked independently for every entry.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

/-- The proposed pool number of each base-eight histogram. -/
@[expose]
def dictionary : List (ℕ × ℕ) :=
  [(9223653520421683209,20), (590313825306987725313,21), (73789228163373465665,21),
    (4722510602455901802497,20), (105555263782912,4), (3458764514894348288,10),
    (1152921507828137984,5), (2305948562329993216,5), (70371965435904,6),
    (3458799698192695296,8), (9223653521495425032,20), (1152991875498541056,16),
    (9223688704793772040,20), (3458834882564751360,5), (35187593379840,6),
    (105554190073856,7), (3458764515968057344,10), (9223653520421715976,20),
    (10376575025028530184,20), (73789228164447207488,21), (73789228163373498432,21),
    (74942149667980312640,21), (4295000065,1), (1153062242095202305,1),
    (35184372219905,2), (4611686019501129729,2), (35186519670784,4),
    (1152991876572250112,4), (70369818017792,7), (3458799700340113408,7),
    (2305878193585881088,10), (70370891694081,15), (1152991875498508289,15),
    (2305843010287501313,17), (2305878193585848321,17), (73789263347745554496,21),
    (1153027059870597120,6), (2305843010287534080,8), (590313825306987758080,21),
    (591466746811594572288,21), (590313825308061467136,21), (105556337491968,3),
    (3458764513820639232,9), (2305878194659590144,18), (4722510602455901835264,20),
    (4723663523960508649472,20), (4611721202799509504,2), (1152921506754428928,5),
    (2305948563403702272,6), (2305878196807008256,7), (70369817919491,10),
    (1152991873351122944,10), (590313860491359814144,21), (3221291009,4),
    (2305948562329960449,4), (2147581953,6), (3458834882564718593,6),
    (70368744275969,8), (3458764515968024577,8), (105553116332033,10),
    (2305843012434919425,10), (3458834883638460416,4), (1153027057723179008,8),
    (2305843012434952192,8), (4722510602456975544320,20), (4722510637640273891328,20),
    (144189957014028288,11), (4724672325878993190912,14), (1297041090729250817,19),
    (4722366518055225266177,19), (598135399251984,12), (9444733000925004693504,12),
    (1152921521787273216,13), (1441160676851613696,13), (83012600200228241472,20),
    (590313825306987729408,20), (73789228163373469760,21), (599537197343842501120,21)]

/-- Number zero records a missing entry. -/
@[expose]
def rank (x : ℕ) :=
  match dictionary.find? (fun p => p.1 == x) with
  | some p => p.2
  | none => 0

/-- Candidate scores from the first histogram of each type. -/
@[expose]
noncomputable def pools : List (List ℕ) := eval% (
  let entries := delta% dictionary
  let weight := delta% Quarter.evenWeight
  let choices := (List.range 64).filter fun m => (List.range 6).countP m.testBit == 3
  (List.range 22).map fun i =>
    match entries.find? (fun p => p.2 == i) with
    | none => []
    | some (x,_) =>
      let ds := (List.range 25).flatMap fun d => List.replicate ((x >>> (3*d))%8) d
      (choices.map fun m => Id.run do
        let mut t := 0
        for j in [:6] do
          for k in [:6] do
            let w := weight ((ds.getD j 0 + 25 - ds.getD k 0)%25)
            t := t + (if m.testBit j == m.testBit k then w else 2^40-w)
        return t % 2^40).eraseDups)

/-- All candidates from one pool, with the empty list for a missing type. -/
@[expose]
noncomputable def pool (i : ℕ) := pools.getD i []

/-- Proposed two groups of four pool numbers for each comparison. -/
@[expose]
def partitions : List (List ℕ × List ℕ) :=
  [([1, 17, 20, 20], [1, 17, 21, 21]),
    ([2, 15, 20, 20], [2, 15, 21, 21]),
    ([2, 16, 20, 20], [4, 10, 21, 21]),
    ([3, 16, 20, 20], [9, 18, 21, 21]),
    ([4, 4, 20, 20], [8, 8, 21, 21]),
    ([4, 5, 20, 20], [5, 10, 21, 21]),
    ([4, 6, 20, 20], [8, 10, 21, 21]),
    ([5, 5, 20, 20], [7, 7, 21, 21]),
    ([5, 10, 20, 20], [6, 7, 21, 21]),
    ([6, 7, 20, 20], [7, 8, 21, 21]),
    ([11, 13, 19, 19], [12, 14, 20, 21])]

end ConductorDescent.Pentagon.Eighth
