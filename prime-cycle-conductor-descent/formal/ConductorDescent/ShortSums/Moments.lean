module

public import ConductorDescent.Statements.TwoCycles
import ConductorDescent.Boundary.Moments

/-!
# Positions from the two orientations of the crossing equations

Insert zeros outside the fixed blocks. Summing over all exponents at
each site allows repeated positions. Conjugating a crossing at the
inverse lag interchanges the two words.
-/

public section

namespace ConductorDescent

open Boundary

universe u

variable {r : ℕ} {G : Type u} [Fintype G]

private theorem include_sum {I : Type*} [Fintype I] (v : I → CycloRing r) :
    ((∑ i, v i : CycloRing r) : ℂ) = ∑ i, (v i : ℂ) :=
  map_sum (Algebra.adjoin ℤ ({root r} : Set ℂ)).val.toRingHom v Finset.univ

private theorem lift_word (pr : r.Prime) {F : G → ℂ}
    (letters : ∀ x, F x = 0 ∨ F x ∈ roots r) (h : rowSum F = -1) :
    ∃ A : G → CycloRing r, weight A = -1 ∧ ∀ x, (A x : ℂ) = F x := by
  have ring (x : G) : F x ∈ Algebra.adjoin ℤ ({root r} : Set ℂ) := by
    rcases letters x with e | m
    · rw [e]
      exact Subalgebra.zero_mem _
    · exact root_in_ring pr m
  refine ⟨fun x => ⟨F x, ring x⟩, ?_, fun _ => rfl⟩
  apply Subtype.ext
  simp only [weight, include_sum, Subalgebra.coe_neg, Subalgebra.coe_one]
  exact h

variable [Group G] [DecidableEq G]

private theorem forward_crossing (pr : r.Prime) (u : Fin r → G)
    {F : G → ℂ} {A : G → CycloRing r} (lift : ∀ x, (A x : ℂ) = F x) (t : G) :
    ((crossing (cycleWord r u) (fun x => conjugate pr (A x)) t : CycloRing r) : ℂ) =
      cycleCrossing (root r) u F t := by
  rw [coe_crossing]
  change (∑ x, (cycleWord r u x : ℂ) * star (A (x * t) : ℂ)) = _
  simp only [cycleWord, include_sum, Finset.sum_mul, lift]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [apply_ite, ite_mul, alpha]

private theorem reverse_crossing (pr : r.Prime) (u : Fin r → G)
    {F : G → ℂ} {A : G → CycloRing r} (lift : ∀ x, (A x : ℂ) = F x) (t : G) :
    ((crossing A (fun x => conjugate pr (cycleWord r u x)) t : CycloRing r) : ℂ) =
      star (cycleCrossing (root r) u F t⁻¹) := by
  rw [← forward_crossing pr u lift, coe_crossing, coe_crossing]
  change (∑ x, (A x : ℂ) * star (cycleWord r u (x * t) : ℂ)) =
    star (∑ x, (cycleWord r u x : ℂ) * star (A (x * t⁻¹) : ℂ))
  rw [star_sum]
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro x
  simp [mul_comm]

/-- A quotient records a reflection in one orientation and a translation in the other. -/
theorem two_time_moments :
  ∀ (r ℓ : ℕ) (G : Type u) [Group G] [Fintype G],
    r.Prime → ℓ.Prime →
    ∀ π : G →* Multiplicative (ZMod ℓ), Function.Surjective π →
    ∀ u v : Fin r → G, ∀ F H : G → ℂ,
      (∀ x, F x = 0 ∨ F x ∈ roots r) → (∀ x, H x = 0 ∨ H x ∈ roots r) →
      rowSum F = -1 → rowSum H = -1 →
      let ρ := fun x => (π x).toAdd
      let ω := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
      ((∀ t, cycleCrossing ω u F t + cycleCrossing ω v H t = 0) →
        ∃ c, ∀ j, ρ (u j) + ρ (v j) = c) ∧
      ((∀ t, cycleCrossing ω u F t + star (cycleCrossing ω v H t⁻¹) = 0) →
        ∃ c, ∀ j, ρ (u j) - ρ (v (-j)) = c) := by
  classical
  intro r ℓ G _ _ pr _ π _ u v F H hf hh sf sh
  obtain ⟨A, a, la⟩ := lift_word pr hf sf
  obtain ⟨B, b, lb⟩ := lift_word pr hh sh
  constructor
  · intro h
    apply equal_sign_projected_locations π pr u v A B a b
    intro t
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_zero, forward_crossing pr u la, forward_crossing pr v lb]
    exact h t
  · intro h
    apply opposite_sign_projected_locations π pr u v A B a b
    intro t
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_zero, forward_crossing pr u la, reverse_crossing pr v lb]
    exact h t

end ConductorDescent
