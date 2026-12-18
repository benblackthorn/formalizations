module

public import ConductorDescent.Interval.PrismValues

/-!
# Possible energies of a double grade

An odd fibre total forces some colour to occur exactly
once in that fibre. The missing mark in grade zero
also prevents all seven colours from doubling.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

variable {A : Grid} {D : Strip} {m : Fin 7 → ℕ}

theorem number_eq (a : Frame 9 m A D) (i c : Fin 7) :
    number (profile A i c) + (if i = 0 ∧ c = 0 then 1 else 0) = m i := by
  have h := a.full (join i c)
  have eq : join i c = 0 ↔ i = 0 ∧ c = 0 :=
    (by decide : ∀ i c, join i c = 0 ↔ i = 0 ∧ c = 0) i c
  simp only [Nine.three_sum, grade_join, eq] at h
  exact h

private theorem even {x : Nine.Triple} (n : number x ≤ 2) (t : doubled x) :
    2 ∣ x.1 ∧ 2 ∣ x.2.1 ∧ 2 ∣ x.2.2 := by
  simp only [number, doubled, decide_eq_true_eq] at *
  omega

theorem bounded {i : Fin 7} (a : Frame 9 m A D) (hi : m i = 2)
    (mark : i = 0 ∨ ∃ y, ¬ 2 ∣ D y i) :
    ∃ k : ℕ, k < 7 ∧ energy A i = ↑(7 + 3*k) := by
  let s := univ.filter fun c => doubled (profile A i c)
  have size (c) : 1 ≤ number (profile A i c) ∧ number (profile A i c) ≤ 2 := by
    have e := number_eq a i c
    split at e <;> omega
  have strict : s ⊂ univ := by
    refine ⟨subset_univ _,fun all => ?_⟩
    have t (c) : doubled (profile A i c) := (mem_filter.mp (all (mem_univ c))).2
    rcases mark with rfl | ⟨y, odd⟩
    · have z := number_eq a 0 0
      have q := t 0
      simp only [number, doubled, decide_eq_true_eq, and_self, ite_true] at z q
      omega
    apply odd
    rw [a.fold]
    refine dvd_sum fun c _ => ?_
    obtain ⟨x,u,v⟩ := even (size c).2 (t c)
    obtain ⟨y,rfl⟩ := (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).surjective y
    fin_cases y
    · exact x
    · exact u
    exact v
  refine ⟨s.card,by simpa using card_lt_card strict,?_⟩
  have eq (c : Fin 7) : value A i c * dual A i c =
      1 + if doubled (profile A i c) then 3 else 0 := by
    have h := norm_eq _ (size c).1 (size c).2
    rw [coeff_eq] at h
    exact h
  simp only [energy, eq, sum_add_distrib, ← sum_filter]
  simp [s, nsmul_eq_mul, mul_comm]

end ConductorDescent.Interval.Prism
