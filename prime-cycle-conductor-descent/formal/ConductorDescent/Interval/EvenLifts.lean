module

public import ConductorDescent.Interval.EvenCapacity
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Pooling nonidentity lifts

For a prescribed nonzero difference the identity lag contributes
zero. All other lifts have a prescribed residue.
-/

public section

namespace ConductorDescent.Interval.Even

open Digits Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {H : Type v} [Group H] [Fintype H]
  {E : Type} [AddCommGroup E] [DecidableEq E] [Fintype E]
  {π : G →* H} {a b : G → E} {d : E} {m : ℕ}

/-- All the nonidentity lifts of a given quotient point. -/
@[expose]
noncomputable def lifts (π : G →* H) (y : H) : Finset G :=
  (univ.filter fun t => π t = y).erase 1

omit [Fintype H] in
theorem mem_lifts {t : G} {y : H} : t ∈ lifts π y ↔ t ≠ 1 ∧ π t = y := by
  simp [lifts]

omit [Fintype H] in
theorem count (onto : Function.Surjective π) (y : H) :
    (lifts π y).card = population π univ 1 - (if y = 1 then 1 else 0) := by
  rw [← population_equal onto y,lifts,population]
  by_cases h : y = 1
  · rw [card_erase_of_mem (by simp [h]),ite_eq_left h]
  rw [erase_eq_of_notMem (by simp [Ne.symm h]),ite_eq_right h,Nat.sub_zero]

theorem total (π : G →* H) (a b : G → E) (y : H) (ne : d ≠ 0) :
    mass (table π a) y d + mass (table π b) y d =
      ∑ t ∈ lifts π y, (column a t d + column b t d) := by
  rw [← fibre_mass,← fibre_mass,← sum_add_distrib,lifts]
  by_cases h : 1 ∈ univ.filter (fun t => π t = y)
  · have eq := add_sum_erase _ (fun t => column a t d + column b t d) h
    have one (g : G → E) : column g 1 d = 0 := by simp [column,Ne.symm ne]
    simpa only [one,zero_add] using eq.symm
  rw [erase_eq_of_notMem h]

theorem residue (π : G →* H) (y : H) (ne : d ≠ 0)
    (h : ∀ t, t ≠ 1 → (column a t d + column b t d) % m = 2) :
    mass (table π a) y d + mass (table π b) y d ≡ (lifts π y).card * 2 [MOD m] := by
  rw [total π a b y ne,← smul_eq_mul,← sum_const]
  refine Nat.ModEq.sum fun t ht => ?_
  rw [Nat.ModEq,← Nat.mod_mod (column a t d + column b t d) m,h t (mem_lifts.mp ht).1]

end ConductorDescent.Interval.Even
