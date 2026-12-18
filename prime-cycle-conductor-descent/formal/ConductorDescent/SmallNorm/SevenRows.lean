module

public import ConductorDescent.Boundary.Shortage
public import ConductorDescent.SmallNorm.SevenDifferences
public import ConductorDescent.Statements.NineteenCompanions
import ConductorDescent.Boundary.Splitting
import ConductorDescent.SmallNorm.Nonzero
import ConductorDescent.SmallNorm.OddClassification
import ConductorDescent.SmallNorm.RelativePowers

/-!
# The companion of a vanishing row

Phase the companion to a sum of seventh roots or to an element of the
fifteenth cyclotomic ring. The second case needs both three and five.
For least prime seven and order at most 27, the shortage bound places the
seventh roots in the phased row, and the remaining letters split into cycles.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The three-set of exponents or its four-element complement. -/
@[expose]
def SeventhPart (S : Finset (Fin 7)) : Prop :=
  ∃ T : Finset (Fin 7), DifferenceTriple T ∧
    (∃ x d : Fin 7, d ≠ 0 ∧ T = {x, x + d, x + 3 * d}) ∧ (S = T ∨ S = Tᶜ)

-- Only the selected seventh roots enter this multiset. The order of the
-- ambient group does not enter its definition.
export Statements.Order19 (seventhBag)

theorem seventh_card (S : Finset (Fin 7)) : (seventhBag S).card = S.card := by
  simp [seventhBag]

theorem SeventhPart.size {S : Finset (Fin 7)} (part : SeventhPart S) :
    S.card = 3 ∨ S.card = 4 := by
  obtain ⟨T, h, _, rfl | rfl⟩ := part
  · exact .inl h.1
  exact .inr (by rw [card_compl, Fintype.card_fin, h.1])

theorem seventh_letters (sd : 7 ∣ k) (S : Finset (Fin 7)) : AllLetters k (seventhBag S) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact letter_of_dvd sd (letter_pow (root_primitive 7 (by decide)).pow_eq_one)

/-- The two possible alphabets of the companion sum, with the phase in the
original alphabet and all six directed differences accounted for. -/
theorem companion (ho : Odd k) (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    (7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7),
      SeventhPart S ∧ rowSum (phase a B) = (seventhBag S).sum) ∨
    (15 ∣ k ∧ ∃ a ∈ roots k, rowSum (phase a B) ∈ AddSubgroup.closure (roots 15)) := by
  obtain ⟨hz, two⟩ := partner ho.pos pair zero
  rcases norm_two ho hz two with ⟨sd, a, ha, T, len, choice⟩ | ⟨fd, a, ha, b, hb, eq⟩
  · have triple : DifferenceTriple T := by
      apply seventh_differences len
      rcases choice with h | h
      · exact drop_phase ho.pos ha h two
      have e := drop_phase ho.pos ha h two
      rwa [seventh_complement, star_neg, neg_mul_neg] at e
    left
    refine ⟨sd, a⁻¹, (invPhase ⟨a, ha⟩).2, ?_⟩
    have nz := letter_ne_zero ho.pos.ne' ha
    rcases choice with h | h
    · refine ⟨T, ⟨T, triple, triple.shape, .inl rfl⟩, ?_⟩
      rw [rowSum_phase, h, inv_mul_cancel_left₀ nz]
      rfl
    refine ⟨Tᶜ, ⟨T, triple, triple.shape, .inr rfl⟩, ?_⟩
    rw [rowSum_phase, h, inv_mul_cancel_left₀ nz]
    rfl
  right
  refine ⟨fd, a⁻¹, (invPhase ⟨a, ha⟩).2, ?_⟩
  rw [rowSum_phase, eq, inv_mul_cancel_left₀ (letter_ne_zero ho.pos.ne' ha)]
  exact hb

/-- With no factor three in the alphabet, only the seventh-root case remains. -/
theorem seven_companion (ho : Odd k) (lo : 5 ≤ k.minFac)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    7 ∣ k ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7),
      SeventhPart S ∧ rowSum (phase a B) = (seventhBag S).sum := by
  apply (companion ho pair zero).resolve_right
  intro h
  have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) ((by decide : 3 ∣ 15).trans h.1)
  omega

private theorem prime_after_seven (q : ℕ) (next : NextPrime k 7 q) : 11 ≤ q := by
  have high : ∀ i : Fin 11, 7 < i.val → ¬i.val.Prime := by decide
  by_contra! lt
  exact high ⟨q, lt⟩ next.lt next.prime

/-- A list of at most four letters of the same sum must occur literally.
The remaining letters have zero sum and split into prime cycles. -/
theorem literal_remainder (ho : Odd k) (least : 7 = k.minFac) {X D : Multiset ℂ}
    (letters : AllLetters k X) (mass : X.card ≤ 27) (terms : AllLetters k D)
    (small : D.card ≤ 4) (eq : D.sum = X.sum) :
    ∃ Y, Cycles k Y ∧ X = D + Y := by
  have le : D ≤ X := by
    apply contain_if_small ho.pos least (by decide) _ _ terms letters
      (by omega) eq
    intro q next
    have bound := prime_after_seven q next
    have cost : 3 * 10 ≤ (7 - D.card) * (q - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨Y, form⟩ := exists_add_of_le le
  have sub : D + Y = X := form.symm
  have ly : AllLetters k Y :=
    fun z hz => letters _ (sub ▸ Multiset.mem_add.mpr (.inr hz))
  have len : D.card + Y.card = X.card :=
    (Multiset.card_add _ _).symm.trans (congrArg Multiset.card sub)
  rw [form, Multiset.sum_add] at eq
  exact ⟨Y, short_zero_cycles ho least Y ly (by omega) (add_eq_left.mp eq.symm), form⟩

/-- At least prime seven and length at most 27, all three or four indicated
seventh roots occur literally. Removing them leaves complete cycles. -/
theorem seven_literal (ho : Odd k) (least : 7 = k.minFac) (size : Fintype.card G ≤ 27)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    Cycles k (rowBag A) ∧ ∃ a ∈ roots k, ∃ S : Finset (Fin 7), SeventhPart S ∧
      ∃ Y, Cycles k Y ∧ rowBag (phase a B) = seventhBag S + Y := by
  have first := short_zero_cycles ho least _ (letters_rowBag A pair.1)
    (by rw [card_rowBag]; omega) zero
  obtain ⟨sd, a, ha, S, part, sum⟩ := seven_companion ho (by omega) pair zero
  let X := rowBag (phase a B)
  have letters : AllLetters k X := letters_rowBag _ (phase_row a ha B pair.2.1)
  have mass : X.card = Fintype.card G := card_rowBag _
  refine ⟨first, a, ha, S, part, ?_⟩
  have small := part.size
  exact literal_remainder ho least letters (mass.trans_le size) (seventh_letters sd S)
    (by rw [seventh_card]; omega) sum.symm

end ConductorDescent.SmallNorm
