module

public import ConductorDescent.SmallNorm.EightCodes
public import ConductorDescent.SmallNorm.CosetWeights
import ConductorDescent.SmallNorm.Generators

/-!
# Interpreting the crossing weights

The three finite tests say that the prescribed residue at each
105th root extends by zero to a usable weight. These are all the
conditions needed, independently of how the table was selected.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary Finset

variable {ξ : ℂ} {q s : ℕ}

/-- Read the table weight at the discrete logarithm of a base letter. -/
noncomputable def evaluate (ξ z : ℂ) : ZMod 32749 := by
  classical
  exact if h : ∃ i : Fin 105, ξ ^ i.val = z then weight h.choose.val else 0

theorem evaluate_power (h : IsPrimitiveRoot ξ 105) (n : ℕ) :
    evaluate ξ (ξ ^ n) = weight n := by
  classical
  let i : Fin 105 := ⟨n % 105, Nat.mod_lt _ (by decide)⟩
  have hit : ∃ j : Fin 105, ξ ^ j.val = ξ ^ n := ⟨i, mod_power h n⟩
  have eq : hit.choose.val = n % 105 := h.pow_inj hit.choose.isLt i.isLt
    (hit.choose_spec.trans (mod_power h n).symm)
  rw [evaluate, dite_eq_left hit, eq]
  have mod (N : ℕ) :
      (N >>> (15 * (n % 105 % 105))) % 32768 = (N >>> (15 * (n % 105))) % 32768 := by
    rw [Nat.mod_mod]
  exact congrArg (fun a : ℕ => (a : ZMod 32749)) (mod table)

private theorem row_sum {R : Type*} [AddCommMonoid R] (F : ℂ → R) (Y : Fin q → ℂ) :
    ((rowBag Y).map F).sum = ∑ j, F (Y j) := by
  rw [rowBag, Multiset.map_map]
  rfl

private theorem cycle (h : IsPrimitiveRoot ξ 105) (pos : 105 = s * q) (nz : q ≠ 0)
    (test : ∀ i : Fin 105, (∑ j : Fin q, weight (i.val + s * j.val)) % 32749 = 0)
    (i : Fin 105) : ((cycleBag q (ξ ^ i.val)).map (evaluate ξ)).sum = 0 := by
  have : NeZero q := ⟨nz⟩
  rw [cycle_generator (h.pow (by decide) pos), row_sum]
  simp only [← pow_mul, ← pow_add, evaluate_power h, ← Nat.cast_sum]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (test i))

theorem test (h : IsPrimitiveRoot ξ 105) : CosetWeight (evaluate ξ) := by
  constructor
  · intro z hz
    have miss : ¬ ∃ i : Fin 105, ξ ^ i.val = z := by
      rintro ⟨i, rfl⟩
      exact hz (letter_pow h.pow_eq_one)
    rw [evaluate, dite_eq_right miss]
  intro q prime dv z hz
  obtain ⟨j, lo, rfl⟩ := h.eq_pow_of_pow_eq_one hz
  have lengths : q = 3 ∨ q = 5 ∨ q = 7 := by
    rw [show 105 = 3 * (5 * 7) by decide, prime.dvd_mul, prime.dvd_mul] at dv
    exact dv.imp ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp)
      (Or.imp ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp)
        ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp))
  rcases lengths with rfl | rfl | rfl
  · exact cycle h (s := 35) rfl prime.ne_zero cycle_three ⟨j, lo⟩
  · exact cycle h (s := 21) rfl prime.ne_zero cycle_five ⟨j, lo⟩
  exact cycle h (s := 15) rfl prime.ne_zero cycle_seven ⟨j, lo⟩

end ConductorDescent.SmallNorm.Eight
