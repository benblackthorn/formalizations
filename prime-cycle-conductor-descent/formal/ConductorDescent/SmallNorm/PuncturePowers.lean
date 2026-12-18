module

public import ConductorDescent.SmallNorm.PuncturedCycles
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The projected labels of punctured pentagons

For pentagons punctured at seventh roots, all entries are thirty-fifth
roots. Each nontrivial fifth root occurs once per pentagon after raising
entries to the seventh power.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

variable {p k : ℕ} {C : Multiset ℂ} {z : ℂ}

theorem punctures_letters (pp : p.Prime) (legal : AllLetters k C) :
    AllLetters (p * k) (punctures p C) := by
  induction C using Multiset.induction_on with
  | empty => simp [AllLetters, punctures]
  | cons z C ih =>
    rw [punctures_cons]
    intro w hw
    rcases Multiset.mem_add.mp hw with here | tail
    · have hit : w ∈ cycleBag p z := recover_puncture pp z ▸ Multiset.mem_cons_of_mem here
      change w ^ (p * k) = 1
      rw [pow_mul, cycle_power pp hit, pow_right_comm, legal z (Multiset.mem_cons_self _ _),
        one_pow]
    exact ih (fun a ha => legal a (Multiset.mem_cons_of_mem ha)) _ tail

private theorem count_one (hz : z ∈ roots 7) (c : ℂ) :
    powerCount 7 c (puncture 5 z) = if c ^ 5 = 1 ∧ c ≠ 1 then 1 else 0 := by
  have eq := count_coprime (by decide : 0 < 7) hz (by decide : Nat.Prime 5)
    (by decide : Nat.Coprime 5 7) c
  rw [← recover_puncture (by decide : Nat.Prime 5), powerCount, Multiset.map_cons,
    Multiset.count_cons, ← powerCount, hz, one_pow] at eq
  by_cases base : c = 1
  · subst c
    simpa using eq
  simp [base] at eq
  simpa [base] using eq

theorem count_punctures (legal : AllLetters 7 C) (c : ℂ) :
    powerCount 7 c (punctures 5 C) = if c ^ 5 = 1 ∧ c ≠ 1 then C.card else 0 := by
  induction C using Multiset.induction_on with
  | empty => simp [punctures, powerCount]
  | cons z C ih =>
    rw [punctures_cons, powerCount_add, count_one (legal z (Multiset.mem_cons_self _ _)),
      ih (fun a ha => legal a (Multiset.mem_cons_of_mem ha)), Multiset.card_cons]
    split <;> omega

end ConductorDescent.SmallNorm
