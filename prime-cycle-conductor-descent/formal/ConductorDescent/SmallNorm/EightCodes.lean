module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# A crossing test on eight sites

The 105 residues are packed in fifteen-bit fields. Symbols 0 to 104
refer to the base coset. A free block may occupy the same coset at
any offset, or a different one, coded by adding 105. The mask
must contain every first-row residue and avoid the complementary
residues from the second row. Other bits may be set freely.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

/-- Coset and exponent symbols for a row on eight sites. -/
abbrev Code := Fin 8 → ℕ

/-- Residues in increasing order of the exponent, packed from the low end. -/
@[expose]
def table : ℕ :=
  0xa63db075fe106f4d5b650b9a0dc17bbfd7cabfd3743c7817a854154a1df8 +
  0x6cc8ef36dae088f2e0a55584e6782d84d4fb02cbf3d4a380b7ca23a08408 * 2 ^ 240 +
  0x6d1e734b0f9b67c4eda5dcd8e7c99f0b8538d1abfa19de1e2cef148f70e9 * 2 ^ 480 +
  0x2ee69db5b3e61f339a4da3c0b5ba3fdee57f82cb8d971bfc1bdc9d1f816b * 2 ^ 720 +
  0x2aac5c14447db5c779ad993874a91e6779c3c50ceb57f9c68170a4cfb1cf * 2 ^ 960 +
  0x285dab6c37a3fc2d83b4c782044741be507015ea5597e7d8109abc1689cc * 2 ^ 1200 +
  0x000000000000000000000000002a9442a102f61e3fa6ee55f7fae0bdb41b * 2 ^ 1440

/-- Weight of a product with the given exponent in the base. -/
@[expose]
def weight (i : ℕ) : ℕ := (table >>> (15 * (i % 105))) % 32768

/-- Weight of the relative exponent within one coset, zero across cosets. -/
@[expose]
def edge (i j : ℕ) : ℕ :=
  if i / 105 = j / 105 then weight (i % 105 + 105 - j % 105) else 0

/-- Offset 105 puts a free block in the second coset. -/
@[expose]
def place (d : Fin 106) (i : ℕ) : ℕ :=
  if d.val = 105 then 105 + i % 105 else (d.val + i) % 105

/-- The step of the free block bounds the necessary offsets.
The final value indicates an external phase. -/
@[expose]
def offset {m : ℕ} (d : Fin (m + 1)) : Fin 106 :=
  if h : d.val < m ∧ d.val < 105 then ⟨d.val, by omega⟩ else 105

/-- A triangle and a pentagon with arbitrary relative phase. -/
@[expose]
def first (d : Fin 106) : Code :=
  ![0, 35, 70, place d 0, place d 21, place d 42, place d 63, place d 84]

/-- The positive triple of seventh roots and a free pentagon. -/
@[expose]
def freeFive (d : Fin 106) : Code :=
  ![0, 15, 45, place d 0, place d 21, place d 42, place d 63, place d 84]

/-- A fifteenth-root core with one free triangle. -/
@[expose]
def freeThree (d : Fin 106) : Code :=
  ![35, 56, 91, 14, 49, place d 0, place d 35, place d 70]

/-- Four punctured triangles at the complementary seventh roots. -/
@[expose]
def fourPairs : Code := ![65, 100, 95, 25, 5, 40, 20, 55]

/-- Two fifth roots and a translated punctured seven-cycle. -/
@[expose]
def long : Code := ![42, 63, 85, 100, 10, 25, 40, 55]

/-- One of the three seventh roots marks a pentagon, the other two triangles. -/
@[expose]
def mixed (i : Fin 3) : Code :=
  ![![21, 42, 63, 84, 50, 85, 80, 10],
    ![36, 57, 78, 99, 35, 70, 80, 10],
    ![66, 87, 3, 24, 35, 70, 50, 85]] i

/-- All directed products across the two halves. -/
@[expose]
def score (W : Code) (s : Fin 8 → Bool) : ℕ :=
  ∑ i, ∑ j, if s i = s j then 0 else edge (W i) (W j)

/-- Possible residues of the vanishing row. -/
@[expose]
def mask : ℕ :=
  2 ^ 119 + 2 ^ 339 + 2 ^ 547 + 2 ^ 742 + 2 ^ 1273 + 2 ^ 1437 + 2 ^ 2061 +
  2 ^ 2144 + 2 ^ 2503 + 2 ^ 2608 + 2 ^ 2933 + 2 ^ 3025 + 2 ^ 3336 + 2 ^ 4038 +
  2 ^ 4186 + 2 ^ 4502 + 2 ^ 4669 + 2 ^ 4696 + 2 ^ 4875 + 2 ^ 5542 + 2 ^ 5725 +
  2 ^ 5758 + 2 ^ 5891 + 2 ^ 6584 + 2 ^ 6707 + 2 ^ 7262 + 2 ^ 7854 + 2 ^ 8599 +
  2 ^ 8841 + 2 ^ 9459 + 2 ^ 9544 + 2 ^ 9612 + 2 ^ 9669 + 2 ^ 9799 + 2 ^ 10729 +
  2 ^ 10986 + 2 ^ 11117 + 2 ^ 11857 + 2 ^ 12467 + 2 ^ 12832 + 2 ^ 12859 + 2 ^ 12881 +
  2 ^ 12945 + 2 ^ 12952 + 2 ^ 13341 + 2 ^ 13928 + 2 ^ 13942 + 2 ^ 14440 + 2 ^ 14609 +
  2 ^ 14989 + 2 ^ 15372 + 2 ^ 15990 + 2 ^ 16095 + 2 ^ 16314 + 2 ^ 16520 + 2 ^ 16679 +
  2 ^ 17235 + 2 ^ 17405 + 2 ^ 18348 + 2 ^ 18877 + 2 ^ 18931 + 2 ^ 19202 + 2 ^ 19460 +
  2 ^ 19483 + 2 ^ 19860 + 2 ^ 20068 + 2 ^ 20190 + 2 ^ 20697 + 2 ^ 21051 + 2 ^ 21430 +
  2 ^ 21623 + 2 ^ 21740 + 2 ^ 21870 + 2 ^ 22322 + 2 ^ 22701 + 2 ^ 22932 + 2 ^ 23190 +
  2 ^ 23298 + 2 ^ 23379 + 2 ^ 24223 + 2 ^ 24560 + 2 ^ 24573 + 2 ^ 25161 + 2 ^ 25416 +
  2 ^ 26060 + 2 ^ 26073 + 2 ^ 26163 + 2 ^ 26257 + 2 ^ 26656 + 2 ^ 27417 + 2 ^ 28203 +
  2 ^ 28872 + 2 ^ 28983 + 2 ^ 29196 + 2 ^ 29424 + 2 ^ 29449 + 2 ^ 29574 + 2 ^ 29946 +
  2 ^ 31050 + 2 ^ 31061 + 2 ^ 31162 + 2 ^ 31906 + 2 ^ 32127 + 2 ^ 32432 + 2 ^ 32454 +
  2 ^ 32717

/-- One site is fixed on the first half since complementing both colors
does not change any of the products that are counted. -/
@[expose]
def colors (a b c d e f g : Bool) : Fin 8 → Bool := ![true, a, b, c, d, e, f, g]

/-- The count of sites on the first half. -/
@[expose]
def count (s : Fin 8 → Bool) : ℕ := ∑ i, if s i then 1 else 0

theorem cycle_three : ∀ i : Fin 105,
    (∑ j : Fin 3, weight (i.val + 35 * j.val)) % 32749 = 0 := by decide +kernel

theorem cycle_five : ∀ i : Fin 105,
    (∑ j : Fin 5, weight (i.val + 21 * j.val)) % 32749 = 0 := by decide +kernel

theorem cycle_seven : ∀ i : Fin 105,
    (∑ j : Fin 7, weight (i.val + 15 * j.val)) % 32749 = 0 := by decide +kernel

theorem first_checked : ∀ a b c d e f g, count (colors a b c d e f g) = 4 →
    ∀ t : Fin (21 + 1), mask.testBit
      (score (first (offset t)) (colors a b c d e f g) % 32749) = true := by
  intro a b
  cases a <;> cases b <;> decide +kernel

end ConductorDescent.SmallNorm.Eight
