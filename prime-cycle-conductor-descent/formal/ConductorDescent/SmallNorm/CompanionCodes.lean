module

public import ConductorDescent.SmallNorm.CanonicalMarks

/-!
# From a completed companion to its time equations

The decomposition bounds the number of labels as well as the
possible words. Any ordering of a word gives the same restrictions
after matching occurrences. The complementary four seventh roots
are replaced by the triple in the time equations.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {k d : ℕ} {A B : G → ℂ}
  {ξ : ℂ} {D : Fin d → ℕ}

/-- Every code word for the given bag has a numbering obeying
the time equations. -/
@[expose]
def Compatible (ξ : ℂ) (D : Fin d → ℕ) (B : G → ℂ) : Prop :=
  ∀ {n} {W : Fin n → ℕ}, codes ξ (rowBag B) = bag W →
    ∃ t : Fin n ≃ G, Equations D W t ∧ ∀ i, Reads ξ (W i) (B (t i))

theorem compatible (ho : Odd k) (three : 3 ∣ k) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) (h : IsPrimitiveRoot ξ 105) (legal : AllLetters k (marks ξ D))
    (small : ∀ i, D i < 105)
    (eq : rowSum B = (marks ξ D).sum ∨ rowSum B + (marks ξ D).sum = 0)
    (few : (powerImage 105 (rowBag B)).card ≤ 5) : Compatible ξ D B := by
  intro n W word
  obtain ⟨t, read⟩ := codes_match h word
  exact ⟨t, read_equations ho three pair zero legal small eq few h t read, read⟩

omit [CommGroup G] in
theorem coded_length (ξ : ℂ) (B : G → ℂ) :
    (codes ξ (rowBag B)).card = Fintype.card G := by rw [codes_card, card_rowBag]

omit [CommGroup G] [Fintype G] in
theorem base_word {n} {W : Fin n → ℕ} {t : Fin n ≃ G}
    (read : ∀ i, Reads ξ (W i) (B (t i))) (small : ∀ i, W i < 105) :
    ∀ i, B (t i) = ξ ^ W i := by
  intro i
  simpa only [Reads, ite_eq_left (small i)] using read i

omit [CommGroup G] in
theorem coded_marks (ho : Odd k) (h : IsPrimitiveRoot ξ 105)
    (split : Cycles k (rowBag B + marks ξ D)) (small : ∀ i, D i < 105)
    (three : DistinctCubes D) (len : Fintype.card G + d ≤ 15) :
    Blocks (codes ξ (rowBag B) + bag D) ∧ (powerImage 105 (rowBag B)).card ≤ 5 :=
  marked_blocks ho h split (by rwa [card_rowBag]) small three

end ConductorDescent.SmallNorm.Time
