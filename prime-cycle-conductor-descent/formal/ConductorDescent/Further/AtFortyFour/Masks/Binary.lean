module

public import ConductorDescent.Further.AtFortyFour.Masks.Trace

/-!
# Binary fibres of length eleven

Only words of weight divisible by three need inspection.
Each test entry sums six sites. A triple leaves
a site outside the translates on which its test vanishes.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- A word over the ternary field whose entries are all zero or one. -/
abbrev Binary (x : Word) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- Sum of the least nonnegative digit representatives, equal to the support size for a binary
word. -/
@[expose]
def size (x : Word) : ℕ := ∑ i, (x i).val

/-- Number of positions at which the word vanishes. -/
@[expose]
def holes (q : Word) : ℕ := (univ.filter fun i => q i = 0).card

/-- The site lies in a translate of the six-set centred at a zero of `q`. -/
abbrev Covered (q : Word) (i : J) : Prop := ∃ a ∈ six, q (i-a) = 0

/-- The indicator of the six-set translated by `j` on the eleven-cycle. -/
@[expose]
def translate (j i : J) : ZMod 3 := if i-j ∈ six then 1 else 0

private def bits (s : Fin 2048) (i : J) : Bool := s.val.testBit i.val

private theorem all_bits : Function.Surjective bits := by
  suffices Function.Bijective bits from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_fun, ZMod.card, Fintype.card_bool, Fintype.card_fin]; rfl⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i < 11
  · simpa only [bits, ZMod.val_natCast, Nat.mod_eq_of_lt b] using congrFun h (i : J)
  have p : 2048 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le p), Nat.testBit_lt_two_pow (y.isLt.trans_le p)]

private def unpack (s : Fin 2048) (i : J) : ZMod 3 := if bits s i then 1 else 0

private theorem binary_unpack (x : Word) (h : Binary x) : ∃ s, unpack s = x := by
  obtain ⟨s, hs⟩ := all_bits fun i => decide (x i = 1)
  refine ⟨s, ?_⟩
  funext i
  rcases h i with e | e <;> simp [unpack, hs, e]

/-- Coverage, binary partner and translate tests for a fibre `x` and its overlap word `q`. -/
abbrev FibreFacts (x q : Word) : Prop :=
  (x = 0 ∨ 6 ≤ size x ∨ (holes q = 2 ∧ ∃ j, ¬Covered q j)) ∧
  (holes q = 2 → ∀ j, x j ≠ 0 → Covered q j) ∧
  (Binary (x+q) → q = 0) ∧
  (q = 0 → x = 0 ∨ ∃ j, x = translate j)

private abbrev entry (s : Fin 2048) : Prop :=
  ∑ i, unpack s i = 0 → FibreFacts (unpack s) (test (unpack s))

private abbrev block (k : Fin 16) : Prop :=
  ∀ i : Fin 128, entry ⟨128*k.val + i.val, by omega⟩

private theorem block0 : block 0 := by decide +kernel
private theorem block1 : block 1 := by decide +kernel
private theorem block2 : block 2 := by decide +kernel
private theorem block3 : block 3 := by decide +kernel
private theorem block4 : block 4 := by decide +kernel
private theorem block5 : block 5 := by decide +kernel
private theorem block6 : block 6 := by decide +kernel
private theorem block7 : block 7 := by decide +kernel
private theorem block8 : block 8 := by decide +kernel
private theorem block9 : block 9 := by decide +kernel
private theorem block10 : block 10 := by decide +kernel
private theorem block11 : block 11 := by decide +kernel
private theorem block12 : block 12 := by decide +kernel
private theorem block13 : block 13 := by decide +kernel
private theorem block14 : block 14 := by decide +kernel
private theorem block15 : block 15 := by decide +kernel

private theorem finite_test (s : Fin 2048) : entry s := by
  have all (k : Fin 16) : block k := by
    fin_cases k
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
  have h := all ⟨s.val / 128, by omega⟩ ⟨s.val % 128, by omega⟩
  have eq : (⟨128 * (s.val / 128) + s.val % 128, by omega⟩ : Fin 2048) = s :=
    Fin.ext (by dsimp; omega)
  exact eq ▸ h

theorem fibre_facts {x : Word} (h : Binary x) (sum : ∑ i, x i = 0) :
    FibreFacts x (test x) := by
  obtain ⟨s, rfl⟩ := binary_unpack x h
  exact finite_test s sum

end ConductorDescent.FortyFour
