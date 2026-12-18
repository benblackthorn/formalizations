module

public import ConductorDescent.SmallNorm.TimeAlphabet

/-!
# Words for the case of ten sites

Each word has a fixed part and at most two free blocks. Symbols
from 105 through 209 specify the relative exponents within one
exterior block. The preliminary bag comparison forgets these
relative exponents.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

/-- The ten site symbols encoding cosets and relative exponents. -/
abbrev Word := Fin 10 → ℕ

/-- Free cycle with its last offset reserved for the exterior case. -/
@[expose]
def symbol {s : ℕ} (x : Fin (s + 1)) (j : ℕ) : ℕ :=
  if x.val < s then x.val + s * j else 105 + s * j

/-- Collapse exterior exponents for the inventory comparison. -/
@[expose]
def plain (W : Word) (i : Fin 10) : ℕ := min (W i) 105

/-- Standard triangle followed by a freely translated seven-cycle. -/
@[expose]
def mixed (x : Fin (15 + 1)) : Word :=
  ![0, 35, 70, symbol x 0, symbol x 1, symbol x 2, symbol x 3, symbol x 4, symbol x 5, symbol x 6]

/-- Standard pentagon followed by a freely translated pentagon. -/
@[expose]
def paired (x : Fin (21 + 1)) : Word :=
  ![0, 21, 42, 63, 84, symbol x 0, symbol x 1, symbol x 2, symbol x 3, symbol x 4]

/-- Five fixed fifteenth roots followed by a free pentagon. -/
@[expose]
def five (x : Fin (21 + 1)) : Word :=
  ![35, 56, 91, 14, 49, symbol x 0, symbol x 1, symbol x 2, symbol x 3, symbol x 4]

/-- Three fixed fifteenth roots and four consecutive fifth roots, then a free triangle. -/
@[expose]
def three (x : Fin (35 + 1)) : Word :=
  ![35, 56, 91, 0, 21, 42, 63, symbol x 0, symbol x 1, symbol x 2]

/-- Four fixed fifteenth roots and two independently translated triangles. -/
@[expose]
def triangles (x : Fin (35 + 1)) (y : Fin (35 + 1)) : Word :=
  ![35, 42, 63, 0, symbol x 0, symbol x 1, symbol x 2, symbol y 0, symbol y 1, symbol y 2]

/-- Complement of the seventh-root triple followed by two free triangles. -/
@[expose]
def double (x : Fin (35 + 1)) (y : Fin (35 + 1)) : Word :=
  ![30, 60, 75, 90, symbol x 0, symbol x 1, symbol x 2, symbol y 0, symbol y 1, symbol y 2]

/-- Seventh roots with indices 3, 0, 1 followed by a free seven-cycle. -/
@[expose]
def seven (x : Fin (15 + 1)) : Word :=
  ![45, 0, 15, symbol x 0, symbol x 1, symbol x 2, symbol x 3, symbol x 4, symbol x 5, symbol x 6]

/-- Ten words with fixed phases for the seventh-root comparison. -/
@[expose]
def fixedSeventh : Fin 10 → Word :=
  ![![35, 70, 36, 57, 78, 99, 66, 87, 3, 24],
    ![21, 42, 63, 84, 50, 85, 66, 87, 3, 24],
    ![21, 42, 63, 84, 36, 57, 78, 99, 80, 10],
    ![65, 100, 95, 25, 5, 40, 6, 27, 48, 69],
    ![65, 100, 95, 25, 96, 12, 33, 54, 20, 55],
    ![65, 100, 81, 102, 18, 39, 5, 40, 20, 55],
    ![51, 72, 93, 9, 95, 25, 5, 40, 20, 55],
    ![15, 45, 56, 77, 98, 14, 91, 7, 28, 49],
    ![45, 0, 71, 92, 8, 29, 1, 22, 43, 64],
    ![0, 15, 101, 17, 38, 59, 31, 52, 73, 94]]

/-- Two words with fixed phases for the fifteenth-root comparison. -/
@[expose]
def fixedFifteenth : Fin 2 → Word :=
  ![![92, 2, 17, 32, 47, 62, 28, 49, 91, 63],
    ![8, 23, 38, 53, 68, 83, 49, 91, 7, 42]]

/-- Possible first rows, up to a common phase. -/
@[expose]
def First (W : Word) : Prop :=
  (∃ x, W = mixed x) ∨ ∃ x, W = paired x

/-- Companion words for either of the two complementary sets of seventh-root marks. -/
@[expose]
def Seventh (W : Word) : Prop :=
  (∃ x y, x ≤ y ∧ W = double x y) ∨ (∃ x, W = seven x) ∨ ∃ i, W = fixedSeventh i

/-- Choices for a completion by the four fifteenth-root marks. -/
@[expose]
def Fifteenth (W : Word) : Prop :=
  (∃ x y, x ≤ y ∧ W = triangles x y) ∨ (∃ x, W = three x) ∨
  (∃ x, W = five x) ∨ ∃ i, W = fixedFifteenth i

/-- The flag records which parity table to use. -/
@[expose]
def Second (f : Bool) (W : Word) : Prop := if f then Fifteenth W else Seventh W

end ConductorDescent.SmallNorm.Time.Ten
