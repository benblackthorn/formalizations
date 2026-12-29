module

public import Cyc22FixtureOrbitTicket

public section

/- Prototype C: skew omitted row keys 6,7,10. This mask has its own
row relations and inverse, not the AP mask’s certificate. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Skew

/-- Nine row labels of the skew prototype. -/
@[expose]
def X : Nine := vec9 0 2 4 8 11 12 14 16 20
/-- Nine column labels of the skew prototype. -/
@[expose]
def Y : Nine := vec9 0 5 8 13 14 15 17 18 20

private abbrev C := packed X Y

/-- Row-recovery coefficients modulo 90971 for the skew prototype. -/
def d (k : D) : Fin 8 → ZMod 90971 :=
  match k.val with
  | 0 => vec8 3319 0 75338 0 88417 68129 23173 14538
  | 1 => vec8 87652 0 29664 0 82396 61240 90699 12234
  | 2 => vec8 3319 0 88417 0 68129 14538 75338 23173
  | 3 => vec8 3319 0 23173 0 75338 88417 14538 68129
  | 4 => vec8 3319 0 14538 0 23173 75338 68129 88417
  | 5 => vec8 87652 0 82396 0 61240 12234 29664 90699
  | 6 => vec8 87652 0 61240 0 12234 90699 82396 29664
  | 7 => vec8 87652 0 90699 0 29664 82396 12234 61240
  | 8 => vec8 3319 0 68129 0 14538 23173 88417 75338
  | _ => vec8 87652 0 12234 0 90699 29664 61240 82396

/-- Row-recovery coefficients modulo 91081 for the skew prototype. -/
def g (k : D) : Fin 8 → ZMod 91081 :=
  match k.val with
  | 0 => vec8 25865 0 60611 0 38653 11976 30036 15022
  | 1 => vec8 65216 0 59136 0 9711 41009 87350 10822
  | 2 => vec8 25865 0 38653 0 11976 15022 60611 30036
  | 3 => vec8 25865 0 30036 0 60611 38653 15022 11976
  | 4 => vec8 25865 0 15022 0 30036 60611 11976 38653
  | 5 => vec8 65216 0 9711 0 41009 10822 59136 87350
  | 6 => vec8 65216 0 41009 0 10822 87350 9711 59136
  | 7 => vec8 65216 0 87350 0 59136 9711 10822 41009
  | 8 => vec8 25865 0 11976 0 15022 30036 38653 60611
  | _ => vec8 65216 0 10822 0 87350 59136 41009 9711

private def inverseRows (i : Fin 8) : Fin 8 → ZMod 90971 :=
  match i.val with
  | 0 => vec8 55708 90918 70168 9229 69530 13204 77984 68115
  | 1 => vec8 33477 14732 48529 27573 9574 51386 394 87248
  | 2 => vec8 43664 36295 29928 56106 89687 68057 55187 75931
  | 3 => vec8 5082 36242 73848 65335 62254 35610 77376 8137
  | 4 => vec8 8352 20409 54866 77022 37287 69393 49229 47326
  | 5 => vec8 67477 89049 50220 65221 14019 10510 43757 23631
  | 6 => vec8 74247 41919 62647 23813 6401 4886 3343 55657
  | _ => vec8 75878 34320 64649 39585 75132 19867 56614 88810

/-- Candidate pivot inverse modulo 90971 for the skew prototype. -/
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

end Cyc22.Eleven.Fixture.Transport.Skew
end
