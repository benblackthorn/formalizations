module

public import ConductorDescent.Applications.OrbitEvaluation
public import ConductorDescent.Applications.TimeConjugation

/-!
# A nonsquare in each of the two tests

Fix a nonzero time step. Its character takes all primitive values
as the frequency varies. If all the values of one test had fixed
square roots, the first fourteen would give such a root of three.
-/

public section

namespace ConductorDescent.Progression

open BinaryOverlap

variable {K : Type*} [Field K] [CharP K 5] {ω : K} {τ : ZMod 29}

private theorem nonsquare (hω : IsPrimitiveRoot ω 29) (hτ : τ ≠ 0)
    {f : ZMod 29 → Coeffs → Coeffs} {c : ZMod 5} {F : K → K}
    (hl : ∀ i, evolve f 14 i = 3 * initial i + c)
    (hm : ∀ d : ZMod 29, ∀ v,
      value (χ ω τ) (f d v) =
        F (χ (χ ω τ) d + (χ (χ ω τ) d)⁻¹) * value (χ ω τ) v) :
    ∃ ξ : K, IsPrimitiveRoot ξ 29 ∧ ¬ FixedSquare (F (χ ξ τ + (χ ξ τ)⁻¹)) := by
  by_contra! h
  have he (n : ℕ) (hn : n ≤ 14) : FixedSquare (value (χ ω τ) (evolve f n)) := by
    induction n with
    | zero =>
      rw [evolve, value_initial]
      exact ⟨1, map_one _, one_pow _⟩
    | succ n ih =>
      let d : ZMod 29 := (n : ZMod 29) + 1
      have hd : d ≠ 0 := by
        rw [ne_eq, ← ZMod.val_eq_zero]
        unfold d
        rw [← Nat.cast_succ, ZMod.val_natCast_of_lt (by omega)]
        omega
      have hh := h (χ ω d) (char_primitive hω hd)
      have hχ : χ (χ ω d) τ = χ (χ ω τ) d := by rw [χ, χ, χ, χ, ← pow_mul, Nat.mul_comm, pow_mul]
      rw [hχ] at hh
      rw [evolve, hm]
      exact hh.mul (ih (by omega))
  have := he 14 le_rfl
  rw [value_last (char_primitive hω hτ) hl] at this
  exact three_nonsquare K this

theorem inner_nonsquare (hω : IsPrimitiveRoot ω 29) (hτ : τ ≠ 0) :
    ∃ ξ : K, IsPrimitiveRoot ξ 29 ∧
      ¬ FixedSquare (innerValue (χ ξ τ + (χ ξ τ)⁻¹)) :=
  nonsquare hω hτ inner_coefficients (value_inner (char_primitive hω hτ))

theorem outer_nonsquare (hω : IsPrimitiveRoot ω 29) (hτ : τ ≠ 0) :
    ∃ ξ : K, IsPrimitiveRoot ξ 29 ∧
      ¬ FixedSquare (outerValue (χ ξ τ + (χ ξ τ)⁻¹)) :=
  nonsquare hω hτ outer_coefficients (value_outer (char_primitive hω hτ))

end ConductorDescent.Progression
