module

public import Cyc22FixtureOrbitTicket

public section

/- Prototype B: AP omitted row keys 3,4,5. The adjacent labels 11 then 10
place the singleton in pivot-omitted position 4. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.OuterAP

/-- Nine row labels of the outer progression prototype. -/
@[expose]
def X : Nine := vec9 0 2 6 8 11 10 12 18 20
/-- Nine column labels of the outer progression prototype. -/
@[expose]
def Y : Nine := vec9 0 5 8 13 14 15 17 18 20

private abbrev C := packed X Y

/-- Row-recovery coefficients modulo 90971 for the outer progression prototype. -/
def d (k : D) : Fin 8 → ZMod 90971 :=
  match k.val with
  | 0 => vec8 87652 82396 61240 29664 90699 0 12234 0
  | 1 => vec8 3319 75338 88417 23173 14538 0 68129 0
  | 2 => vec8 87652 61240 12234 82396 29664 0 90699 0
  | 3 => vec8 87652 29664 82396 90699 12234 0 61240 0
  | 4 => vec8 87652 90699 29664 12234 61240 0 82396 0
  | 5 => vec8 3319 88417 68129 75338 23173 0 14538 0
  | 6 => vec8 3319 68129 14538 88417 75338 0 23173 0
  | 7 => vec8 3319 23173 75338 14538 68129 0 88417 0
  | 8 => vec8 87652 12234 90699 61240 82396 0 29664 0
  | _ => vec8 3319 14538 23173 68129 88417 0 75338 0

/-- Row-recovery coefficients modulo 91081 for the outer progression prototype. -/
def g (k : D) : Fin 8 → ZMod 91081 :=
  match k.val with
  | 0 => vec8 65216 9711 41009 59136 87350 0 10822 0
  | 1 => vec8 25865 60611 38653 30036 15022 0 11976 0
  | 2 => vec8 65216 41009 10822 9711 59136 0 87350 0
  | 3 => vec8 65216 59136 9711 87350 10822 0 41009 0
  | 4 => vec8 65216 87350 59136 10822 41009 0 9711 0
  | 5 => vec8 25865 38653 11976 60611 30036 0 15022 0
  | 6 => vec8 25865 11976 15022 38653 60611 0 30036 0
  | 7 => vec8 25865 30036 60611 15022 11976 0 38653 0
  | 8 => vec8 65216 10822 87350 41009 9711 0 59136 0
  | _ => vec8 25865 15022 30036 11976 38653 0 60611 0

private def inverseRows (i : Fin 8) : Fin 8 → ZMod 90971 :=
  match i.val with
  | 0 => vec8 54329 28854 69823 17820 55182 4268 1997 40641
  | 1 => vec8 14675 7299 71904 40341 46753 85083 66430 31399
  | 2 => vec8 1861 4268 65825 59094 90162 13370 1314 37019
  | 3 => vec8 59509 76778 14193 31462 13311 17638 73333 77660
  | 4 => vec8 78848 23891 69136 79915 33017 51382 59572 59094
  | 5 => vec8 80026 55420 20037 73201 79964 4313 83395 58499
  | 6 => vec8 29392 1247 45188 22106 42050 74908 43638 14384
  | _ => vec8 45245 75156 7778 39945 3445 21951 34205 45188

/-- Candidate pivot inverse modulo 90971 for the outer progression prototype. -/
def W : Inverse := Matrix.of inverseRows

private theorem low0 : ∀ j : Fin 9, rowEq C First.x d 0 j := by decide
private theorem low1 : ∀ j : Fin 9, rowEq C First.x d 1 j := by decide
private theorem low2 : ∀ j : Fin 9, rowEq C First.x d 2 j := by decide
private theorem low3 : ∀ j : Fin 9, rowEq C First.x d 3 j := by decide
private theorem low4 : ∀ j : Fin 9, rowEq C First.x d 4 j := by decide
private theorem low5 : ∀ j : Fin 9, rowEq C First.x d 5 j := by decide
private theorem low6 : ∀ j : Fin 9, rowEq C First.x d 6 j := by decide
private theorem low7 : ∀ j : Fin 9, rowEq C First.x d 7 j := by decide
private theorem low8 : ∀ j : Fin 9, rowEq C First.x d 8 j := by decide
private theorem low9 : ∀ j : Fin 9, rowEq C First.x d 9 j := by decide

private theorem low : ∀ i : Fin 10, ∀ j : Fin 9, rowEq C First.x d i j :=
  cover10 (fun i => ∀ j : Fin 9, rowEq C First.x d i j)
    low0 low1 low2 low3 low4 low5 low6 low7 low8 low9

private theorem high0 : ∀ j : Fin 9, rowEq C Second.x g 0 j := by decide
private theorem high1 : ∀ j : Fin 9, rowEq C Second.x g 1 j := by decide
private theorem high2 : ∀ j : Fin 9, rowEq C Second.x g 2 j := by decide
private theorem high3 : ∀ j : Fin 9, rowEq C Second.x g 3 j := by decide
private theorem high4 : ∀ j : Fin 9, rowEq C Second.x g 4 j := by decide
private theorem high5 : ∀ j : Fin 9, rowEq C Second.x g 5 j := by decide
private theorem high6 : ∀ j : Fin 9, rowEq C Second.x g 6 j := by decide
private theorem high7 : ∀ j : Fin 9, rowEq C Second.x g 7 j := by decide
private theorem high8 : ∀ j : Fin 9, rowEq C Second.x g 8 j := by decide
private theorem high9 : ∀ j : Fin 9, rowEq C Second.x g 9 j := by decide

private theorem high : ∀ i : Fin 10, ∀ j : Fin 9, rowEq C Second.x g i j :=
  cover10 (fun i => ∀ j : Fin 9, rowEq C Second.x g i j)
    high0 high1 high2 high3 high4 high5 high6 high7 high8 high9

private theorem left0 : ∀ j : Fin 8, leftEq C W 0 j := by decide
private theorem left1 : ∀ j : Fin 8, leftEq C W 1 j := by decide
private theorem left2 : ∀ j : Fin 8, leftEq C W 2 j := by decide
private theorem left3 : ∀ j : Fin 8, leftEq C W 3 j := by decide
private theorem left4 : ∀ j : Fin 8, leftEq C W 4 j := by decide
private theorem left5 : ∀ j : Fin 8, leftEq C W 5 j := by decide
private theorem left6 : ∀ j : Fin 8, leftEq C W 6 j := by decide
private theorem left7 : ∀ j : Fin 8, leftEq C W 7 j := by decide

private theorem left : ∀ i : Fin 8, ∀ j : Fin 8, leftEq C W i j :=
  cover8 (fun i => ∀ j : Fin 8, leftEq C W i j)
    left0 left1 left2 left3 left4 left5 left6 left7

theorem rank
    {K : Type} [Field K] [CharZero K] {q : K} (hq : IsPrimitiveRoot q 22) :
    (table q X Y).rank = 8 :=
  from_arrays hq X Y d g W low high left

end Cyc22.Eleven.Fixture.Transport.OuterAP
end
