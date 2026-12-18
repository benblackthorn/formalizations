module

public import ConductorDescent.Interval.NineteenProfile

/-!
# Seven possible profiles

Three are symmetric. Each of the other four has a single
difference occurring twenty-two times. That difference records
the choice of unit around the pentagon.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}
  {n : Fin 5 → ℕ}

/-- The four nonzero bins of a profile, ordered around the pentagon. -/
@[expose]
def Bins (n : Fin 5 → ℕ) (a b c d : ℕ) : Prop :=
  n 1 = a ∧ n 2 = b ∧ n 3 = c ∧ n 4 = d

/-- The three profiles fixed by reversing the lag. -/
@[expose]
def EvenBins (n : Fin 5 → ℕ) : Prop :=
  Bins n 8 8 8 8 ∨ Bins n 15 1 1 15 ∨ Bins n 1 15 15 1

/-- A direction accounting for twenty-two of the thirty-eight differences. -/
@[expose]
def Bias (n : Fin 5 → ℕ) (i : Fin 5) : Prop := i ≠ 0 ∧ n i = 22

theorem Profile.shape (h : Profile n) :
    EvenBins n ∨ Bins n 22 8 1 1 ∨ Bins n 1 22 1 8 ∨
      Bins n 8 1 22 1 ∨ Bins n 1 1 8 22 := by
  have digit (i : Fin 5) (ne : i ≠ 0) : ∃ x : ℕ, n i = 1 + 7 * x :=
    ⟨n i / 7, by have := h.parts i ne; omega⟩
  obtain ⟨a,e1⟩ := digit 1 (by decide)
  obtain ⟨b,e2⟩ := digit 2 (by decide)
  obtain ⟨c,e3⟩ := digit 3 (by decide)
  obtain ⟨d,e4⟩ := digit 4 (by decide)
  have total : a + b + c + d = 4 := by have := h.total; omega
  let v := a + 2 * b + 3 * c + 4 * d
  have three : v = 5 ∨ v = 10 ∨ v = 15 := by unfold v; have := h.residue; omega
  rcases three with low | mid | high
  · exact .inr (.inl (by unfold Bins; unfold v at low; omega))
  · unfold v at mid
    have small : n 1 = 1 ∨ n 1 = 8 ∨ n 1 = 15 := by omega
    rcases small with a | a | a
    · by_cases eq : n 2 = 15
      · exact .inl (.inr (.inr (by unfold Bins; omega)))
      exact .inr (.inr (.inl (by unfold Bins; omega)))
    · by_cases eq : n 2 = 8
      · exact .inl (.inl (by unfold Bins; omega))
      exact .inr (.inr (.inr (.inl (by unfold Bins; omega))))
    exact .inl (.inr (.inl (by unfold Bins; omega)))
  exact .inr (.inr (.inr (.inr (by unfold Bins; unfold v at high; omega))))

theorem Profile.group (h : Profile n) : EvenBins n ∨ ∃ i, Bias n i := by
  rcases h.shape with same | a | b | c | d
  · exact .inl same
  · exact .inr ⟨1, by decide, a.1⟩
  · exact .inr ⟨2, by decide, b.2.1⟩
  · exact .inr ⟨3, by decide, c.2.2.1⟩
  exact .inr ⟨4, by decide, d.2.2.2⟩

end ConductorDescent.Interval.Nineteen
