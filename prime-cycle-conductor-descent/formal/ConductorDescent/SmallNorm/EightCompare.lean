module

public import ConductorDescent.SmallNorm.EightReading
public import ConductorDescent.SmallNorm.EightFilter

/-!
# Exclusion for the eight-site codes

The two row phases may be chosen independently. The use of the same
generator on both sides is essential to the crossing comparison.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]
  {A B : G → ℂ} {ξ : ℂ} {Y : Code}

private theorem bound (W : Code) (h : Second W) : ∀ i, W i < 210 := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl | ⟨i, rfl⟩
  · revert t
    decide +kernel
  · revert t
    decide +kernel
  · decide
  · decide
  revert i
  decide +kernel

private theorem forced (a b c : ℕ)
    (eq : (a : ZMod 32749) + b + (4 : ℕ) • ((c : ZMod 32749) + c) = 0) :
    a % 32749 = (32749 - (b + 8 * c) % 32749) % 32749 := by
  have van : ((↑(a + (b + 8 * c)) : ZMod 32749)) = 0 := by
    rw [← eq, nsmul_eq_mul]
    push_cast
    ring
  have zero := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp van)
  omega

theorem compare (ho : Odd k) (size : Fintype.card G = 8) (pair : (A, B) ∈ legendrePairs k G)
    (h : IsPrimitiveRoot ξ 105) {t : Fin (21 + 1)}
    (left : Fits ξ (first (offset t)) (rowBag A)) (right : Fits ξ Y (rowBag B))
    (second : Second Y) : False := by
  obtain ⟨s, halves, eq⟩ := half_test (test h) ho pair (left.labels h)
    ((right.labels h).trans (by decide)) (p := 2) (a := 2) size
  have lim : ∀ t : Fin (21 + 1), ∀ i, first (offset t) i < 210 := by decide +kernel
  obtain ⟨sA, hA, a⟩ := left.crossings h (lim t) halves
  obtain ⟨sB, hB, b⟩ := right.crossings h (bound Y second) halves
  have one : evaluate ξ 1 = weight 0 := by rw [← pow_zero ξ, evaluate_power h]
  rw [a, b, one] at eq
  have mate : partner (score Y sB) = true :=
    (congrArg mask.testBit (forced _ _ _ eq)).symm.trans (first_mask hA t)
  rw [second_mask hB second] at mate
  contradiction

end ConductorDescent.SmallNorm.Eight
