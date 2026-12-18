module

public import ConductorDescent.Statements.HeightData
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Removing a common divisor of the heights

Divide by the gcd over all actual sites of both rows. The only case with
zero gcd has no moving coordinate.
-/

public section

namespace ConductorDescent.Further.Family

universe u

variable {G : Type u} [Fintype G]

theorem primitive (U : SiteHeights G) :
    ((∀ x, U.1 x = 0) ∧ (∀ x, U.2 x = 0)) ∨
    ∃ (d : ℕ) (V : SiteHeights G), 0 < d ∧
      (∀ x, U.1 x = (d : ℤ) * V.1 x) ∧ (∀ x, U.2 x = (d : ℤ) * V.2 x) ∧
      ∀ m : ℕ, (∀ x, m ∣ (V.1 x).natAbs) → (∀ x, m ∣ (V.2 x).natAbs) → m = 1 := by
  let f := Sum.elim U.1 U.2
  let g := fun x => (f x).natAbs
  let d := Finset.univ.gcd g
  by_cases zero : d = 0
  · have h (i) : f i = 0 := Int.natAbs_eq_zero.mp
      (Finset.gcd_eq_zero_iff.mp zero i (Finset.mem_univ i))
    exact .inl ⟨fun x => h (.inl x), fun x => h (.inr x)⟩
  have div (i) : (d : ℤ) ∣ f i := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]
    exact Finset.gcd_dvd (f := g) (Finset.mem_univ i))
  choose v eq using div
  have pos := Nat.pos_of_ne_zero zero
  refine .inr ⟨d, (fun x => v (.inl x), fun x => v (.inr x)), pos,
    fun x => eq (.inl x), fun x => eq (.inr x), fun m a b => ?_⟩
  have dv : d * m ∣ d := by
    apply Finset.dvd_gcd
    intro i _
    dsimp only [g]
    rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.mul_dvd_mul_left
    cases i with
    | inl x => exact a x
    | inr x => exact b x
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left pos).mp (by simpa using dv))

end ConductorDescent.Further.Family
