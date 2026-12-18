module

public import ConductorDescent.SmallNorm.TimeAlphabet

/-!
# The fifteenth-root inventories at order 9

The free phases are indexed by their offsets, with one more
value for phases outside the base. For each excluded inventory
a twelve-bit key gives the weight index and two distinct sites.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Nine.Fifteenth

universe u

variable {G : Type u} [CommGroup G] {t : Fin 9 ≃ G}

/-- Each vector is a weight packed into four-bit fields. -/
private def book : Fin 4 → ℕ :=
  ![(0x1000000000000008000000000000100000000000000 +
     0x800000000000000000008000000800000001000000100 * 2 ^ 240),
    (0x100000010010000000000000000000000000000000800 +
     0x800000080000000000000000080000000000000000100 * 2 ^ 240),
    (0x1000000100100000000000000000000000000000008008000000 +
     0x800000000000000000800000000000000001000000000 * 2 ^ 240),
    (0x700000004000004200000000000005000002000000200000007000000 +
     0x700000400000000000007500000500000002000005400 * 2 ^ 240)]

private theorem valid : ∀ i, BaseTest 9 (digit (book i)) := by
  unfold BaseTest CycleTest
  decide +kernel

/-- Fixed triple at exponents 35, 56, 91 and a punctured seven-cycle at exponent 84. -/
@[expose]
def rightSeven : Fin 9 → ℕ :=
  ![35, 56, 91, 99, 9, 24, 39, 54, 69]

/-- Fixed triple at exponents 35, 14, 49 and a punctured seven-cycle at exponent 21. -/
@[expose]
def leftSeven : Fin 9 → ℕ :=
  ![35, 14, 49, 36, 51, 66, 81, 96, 6]

/-- Four fixed fifteenth roots followed by a free pentagon. -/
@[expose]
def freeFive (x : Fin (21 + 1)) : Fin 9 → ℕ :=
  ![35, 42, 63, 0, free x 0, free x 1, free x 2, free x 3, free x 4]

/-- Six fixed fifteenth roots followed by a free triangle. -/
@[expose]
def freeThree (x : Fin (35 + 1)) : Fin 9 → ℕ :=
  ![42, 63, 91, 7, 28, 49, free x 0, free x 1, free x 2]

theorem rightSeven_excluded (sys : Equations fifteen rightSeven t) : False := by
  apply sys.no_witness valid (key := 0x148)
  unfold witness Separates
  decide +kernel

theorem leftSeven_excluded (sys : Equations fifteen leftSeven t) : False := by
  apply sys.no_witness valid (key := 0x173)
  unfold witness Separates
  decide +kernel

private def freeFiveKey : ℕ :=
  0x2002002002175000257002002002002156000157002002002002256358 +
     0x2154 * 2 ^ 240

private theorem freeFive_check : ∀ (x : Fin (21 + 1)),
    (x.val = 7 ∨ x.val = 14) ∨
    witness fifteen (freeFive x) book ((freeFiveKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem freeFive_limit {x : Fin (21 + 1)}
    (sys : Equations fifteen (freeFive x) t) :
    x.val = 7 ∨ x.val = 14 :=
  (freeFive_check x).resolve_right (sys.no_witness valid)

private def freeThreeKey : ℕ :=
  0x31031031031187000031031031031031187000178031031031031167000 +
     0x31167031031031031167000168031031031031031000176 * 2 ^ 240

private theorem freeThree_check : ∀ (x : Fin (35 + 1)),
    (x.val = 0 ∨ x.val = 7 ∨ x.val = 14 ∨ x.val = 21 ∨ x.val = 28) ∨
    witness fifteen (freeThree x) book ((freeThreeKey >>> (12 * x.val)) % 4096) := by
  unfold witness Separates
  decide +kernel

theorem freeThree_limit {x : Fin (35 + 1)}
    (sys : Equations fifteen (freeThree x) t) :
    x.val = 0 ∨ x.val = 7 ∨ x.val = 14 ∨ x.val = 21 ∨ x.val = 28 :=
  (freeThree_check x).resolve_right (sys.no_witness valid)

end ConductorDescent.SmallNorm.Time.Nine.Fifteenth
