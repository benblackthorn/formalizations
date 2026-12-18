module

public import ConductorDescent.SmallNorm.ElevenInventory
import ConductorDescent.SmallNorm.CompanionCodes
import ConductorDescent.SmallNorm.ExceptionalCodes

/-!
# Reducing the time equations at order eleven

The short completions over fifteenth roots leave only rows
of fifteenth roots. In the other case just six inventories
remain, including one consisting entirely of seventh roots.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary Seventh

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {k : ℕ} {A B : G → ℂ}
  {ξ : ℂ} {W : Fin 11 → ℕ}

/-- The six inventories still to check by their time equations. -/
@[expose]
def Survives (W : Fin 11 → ℕ) : Prop :=
  W = fourSeven 0 ∨ W = fourSeven 5 ∨ W = fourSeven 10 ∨
  W = fourPairs 0 ∨ W = fourPairs 10 ∨ W = fourPairs 15

private theorem exceptional_choice : ∀ j, bag heptad ≤ exceptionalCodes j →
    exceptionalCodes j = bag exceptionA + bag heptad ∨
    exceptionalCodes j = bag exceptionB + bag heptad ∨
    exceptionalCodes j = bag exceptionC + bag heptad ∨
    exceptionalCodes j = bag exceptionD + bag heptad := by
  decide +kernel

private theorem no_exception (ok : Compatible ξ heptad B)
    (ex : ∃ j, codes ξ (rowBag B) + bag heptad = exceptionalCodes j) : False := by
  obtain ⟨j, eq⟩ := ex
  rcases exceptional_choice j (by rw [← eq]; exact le_add_self) with a | b | c | d
  · obtain ⟨_, sys, _⟩ := ok (add_right_cancel (eq.trans a))
    exact exceptionA_excluded sys
  · obtain ⟨_, sys, _⟩ := ok (add_right_cancel (eq.trans b))
    exact exceptionB_excluded sys
  · obtain ⟨_, sys, _⟩ := ok (add_right_cancel (eq.trans c))
    exact exceptionC_excluded sys
  obtain ⟨_, sys, _⟩ := ok (add_right_cancel (eq.trans d))
  exact exceptionD_excluded sys

private theorem heptad_case (size : Fintype.card G = 11) (ok : Compatible ξ heptad B)
    (split : Blocks (codes ξ (rowBag B) + bag heptad)) :
    ∃ W, Survives W ∧ codes ξ (rowBag B) = bag W := by
  rcases heptad_inventory ((coded_length ξ B).trans size) split with
    ⟨x, eq⟩ | ⟨x, eq⟩ | ⟨x, eq⟩ | ⟨x, eq⟩ | ⟨x, eq⟩
  · obtain ⟨_, sys, _⟩ := ok eq
    refine ⟨_, ?_, eq⟩
    rcases fourSeven_limit sys with e | e | e
    · exact .inl (congrArg fourSeven (Fin.ext e))
    · exact .inr (.inl (congrArg fourSeven (Fin.ext e)))
    exact .inr (.inr (.inl (congrArg fourSeven (Fin.ext e))))
  · obtain ⟨_, sys, _⟩ := ok eq
    exact (threePairs_limit sys).elim
  · obtain ⟨_, sys, _⟩ := ok eq
    exact (longOne_limit sys).elim
  · obtain ⟨_, sys, _⟩ := ok eq
    exact (longLeft_limit sys).elim
  obtain ⟨_, sys, _⟩ := ok eq
  exact (longRight_limit sys).elim

private theorem rest_case (size : Fintype.card G = 11) (ok : Compatible ξ heptad B)
    (split : Blocks (codes ξ (rowBag B) + bag rest)) :
    ∃ W, Survives W ∧ codes ξ (rowBag B) = bag W := by
  rcases rest_inventory ((coded_length ξ B).trans size) split with ⟨x, y, eq⟩ | ⟨x, eq⟩
  · obtain ⟨_, sys, _⟩ := ok eq
    exact (threeEight_limit sys).elim
  obtain ⟨_, sys, _⟩ := ok eq
  refine ⟨_, .inr (.inr (.inr ?_)), eq⟩
  rcases fourPairs_limit sys with e | e | e
  · exact .inl (congrArg fourPairs (Fin.ext e))
  · exact .inr (.inl (congrArg fourPairs (Fin.ext e)))
  exact .inr (.inr (congrArg fourPairs (Fin.ext e)))

omit [CommGroup G] [Fintype G] in
private theorem in_fifteen (h : IsPrimitiveRoot ξ 105) {t : Fin 11 ≃ G}
    (read : ∀ i, Reads ξ (W i) (B (t i))) (small : ∀ i, W i < 105 ∧ W i % 7 = 0) :
    IsRow 15 B := by
  intro g
  obtain ⟨i, rfl⟩ := t.surjective g
  rw [base_word read (fun j => (small j).1)]
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero (small i).2
  rw [hr, pow_mul]
  exact letter_pow (h.pow (by decide) (by decide : 105 = 7 * 15)).pow_eq_one

private theorem fifteen_case (size : Fintype.card G = 11) (h : IsPrimitiveRoot ξ 105)
    (ok : Compatible ξ fifteen B) (split : Blocks (codes ξ (rowBag B) + bag fifteen)) :
    IsRow 15 B := by
  rcases fifteen_inventory ((coded_length ξ B).trans size) split with
    ⟨x, y, eq⟩ | ⟨x, eq⟩ | ⟨x, eq⟩ | ⟨x, eq⟩
  · obtain ⟨_, sys, read⟩ := ok eq
    exact in_fifteen h read (Fifteenth.twoFree_limit sys)
  · obtain ⟨_, sys, read⟩ := ok eq
    exact in_fifteen h read (Fifteenth.freeFive_limit sys)
  · obtain ⟨_, sys, _⟩ := ok eq
    exact (Fifteenth.freeSeven_limit sys).elim
  obtain ⟨_, sys, _⟩ := ok eq
  exact (Fifteenth.freeThree_limit sys).elim

omit [CommGroup G] in
private theorem split_four (ho : Odd k) (three : 3 ∣ k) (size : Fintype.card G = 11)
    {D : Fin 4 → ℕ} (row : IsRow k B) (h : IsPrimitiveRoot ξ 105)
    (legal : AllLetters k (marks ξ D)) (eq : rowSum B + (marks ξ D).sum = 0)
    (small : ∀ i, D i < 105) (cubes : DistinctCubes D) :
    Blocks (codes ξ (rowBag B) + bag D) ∧ (powerImage 105 (rowBag B)).card ≤ 5 := by
  apply coded_marks ho h _ small cubes (by omega)
  have len : (rowBag B + marks ξ D).card = 15 := by
    rw [Multiset.card_add, card_rowBag, marks, card_rowBag, Fintype.card_fin, size]
  apply normal_split ho three
    (fun z hz => (Multiset.mem_add.mp hz).elim (letters_rowBag _ row z) (legal z))
    (by rw [Multiset.sum_add]; exact eq) len.le
  intro a _ exc
  rw [exc, exceptional_card] at len
  omega

theorem reduction (ho : Odd k) (three : 3 ∣ k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    ∃ C, (A, C) ∈ legendrePairs k G ∧
      (IsRow 15 C ∨ ∃ ξ W, IsPrimitiveRoot ξ 105 ∧ Survives W ∧
        ∃ t : Fin 11 ≃ G, Equations heptad W t ∧ ∀ i, C (t i) = ξ ^ W i) := by
  obtain ⟨C, more, ξ, h, forms⟩ := canonical_marks ho pair zero
  refine ⟨C, more, ?_⟩
  rcases forms with ⟨sd, side⟩ | ⟨fd, eq⟩
  · right
    have triple : AllLetters k (marks ξ heptad) := marks_legal h sd (s := 15) rfl (by decide)
    have both : Compatible ξ heptad C ∧
        ∃ W, Survives W ∧ codes ξ (rowBag C) = bag W := by
      rcases side with eq | eq
      · obtain ⟨blocks, few⟩ := completion_inventory ho three h (letters_rowBag _ more.2.1)
          triple eq (by decide) (by unfold DistinctCubes; decide) (by rw [card_rowBag]; omega)
        have ok : Compatible ξ heptad C :=
          compatible ho three more zero h triple (by decide) (.inr eq) few
        exact ⟨ok, heptad_case size ok (blocks.resolve_right (no_exception ok))⟩
      have legal : AllLetters k (marks ξ rest) := marks_legal h sd (s := 15) rfl (by decide)
      obtain ⟨blocks, few⟩ := split_four ho three size more.2.1 h legal eq (by decide)
        (by unfold DistinctCubes; decide)
      have ok : Compatible ξ heptad C :=
          compatible ho three more zero h triple (by decide) (.inl (opposite_marks h eq)) few
      exact ⟨ok, rest_case size ok blocks⟩
    obtain ⟨ok, W, live, eq⟩ := both
    obtain ⟨t, sys, read⟩ := ok eq
    refine ⟨ξ, W, h, live, t, sys, base_word read ?_⟩
    rcases live with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have legal : AllLetters k (marks ξ fifteen) := marks_legal h fd (s := 7) rfl (by decide)
  obtain ⟨blocks, few⟩ := split_four ho three size more.2.1 h legal eq (by decide)
    (by unfold DistinctCubes; decide)
  exact .inl (fifteen_case size h
    (compatible ho three more zero h legal (by decide) (.inr eq) few) blocks)

end ConductorDescent.SmallNorm.Time.Eleven
