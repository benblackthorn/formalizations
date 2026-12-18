module

public import ConductorDescent.Interval.GramFactors

/-!
# A component of row sum ten in order twenty-seven

The endpoint degrees divide the group order and sum to ten.
One must be one and the other nine. All generators in a
component therefore share the same coordinate of degree nine.
-/

public section

namespace ConductorDescent.Interval.Star

universe u v

open Finset Gram Gram.Data
open scoped Classical

variable {I : Type u} [Fintype I] [Nonempty I] {A : Data I} {u : V I} {S : Finset (V I)}
  {c : I → V I → ℤ}

private theorem large (s : A.Simple u S) (sum : A.R = 10) (dv : Fintype.card I ∣ 27)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) :
    ∀ i, ∃ q, q ∈ active (A.axes S) c i ∧ uses c q = 9 := by
  obtain ⟨a, b, _, _, add, degrees⟩ := degree_pair s rep
  have cop := coprime_degrees s rep degrees
  have ne : a ≠ b := by
    intro h
    subst b
    have one : a = 1 := by simpa [Nat.Coprime] using cop
    omega
  have left := (degree_divides s rep add ne degrees).trans dv
  have right := (degree_divides s rep ((Nat.add_comm _ _).trans add) ne.symm
    (fun i q h => (degrees i q h).symm)).trans dv
  have small : ∀ j : Fin 11, j.val ∣ 27 → j.val = 1 ∨ j.val = 3 ∨ j.val = 9 := by decide
  have a' : a = 1 ∨ a = 3 ∨ a = 9 := small ⟨a, by omega⟩ left
  have b' : b = 1 ∨ b = 3 ∨ b = 9 := small ⟨b, by omega⟩ right
  intro i
  obtain ⟨q, r, _, eq, counts⟩ := pair_at s rep i
  have mq : q ∈ active (A.axes S) c i := by simp [eq]
  have mr : r ∈ active (A.axes S) c i := by simp [eq]
  have := degrees i q mq
  have := degrees i r mr
  by_cases high : uses c q = 9
  · exact ⟨q, mq, high⟩
  exact ⟨r, mr, by omega⟩

theorem size (A : Data I) (sum : A.R = 10) (dv : Fintype.card I ∣ 27) :
    Fintype.card I = 9 := by
  obtain ⟨_, S, s⟩ := A.simple_roots
  obtain ⟨c, rep⟩ := A.coefficients s.1.2
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨q, mq, count⟩ := large s sum dv rep i
  let holds := fun j => q ∈ active (A.axes S) c j
  have step (j k) (hj : holds j) (adj : A.B (atom j) (atom k) ≠ 0) : holds k := by
    by_cases eq : j = k
    · exact eq ▸ hj
    obtain ⟨r, rj, rk⟩ := s.share rep adj
    by_cases qr : q = r
    · subst r
      exact rk
    have two : 2 ≤ uses c r := by
      rw [uses]
      exact one_lt_card_iff.mpr ⟨j, k, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp rj).2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp rk).2⟩, eq⟩
    obtain ⟨a, b, _, edges, pair⟩ := pair_at s rep j
    unfold holds at hj
    rw [edges, mem_insert, mem_singleton] at hj rj
    rcases hj with rfl | rfl <;> rcases rj with rfl | rfl <;> omega
  have all := A.conn holds ⟨i, mq⟩ step
  rw [uses, filter_true_of_mem (fun j _ => (mem_filter.mp (all j)).2), card_univ] at count
  exact count

end ConductorDescent.Interval.Star
