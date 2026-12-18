module

public import ConductorDescent.Applications.PentagonWords
public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Boundary.Roots

/-!
# Reading exponents of a split pair

Choose a common primitive root. Equalities of letters, of fifth
powers and of directed products then become equalities of
digits, their labels and their differences.
-/

public section

namespace ConductorDescent.Pentagon

variable {q : ℕ} {ζ : ℂ}

/-- Evaluate an exponent using a common base. -/
@[expose]
noncomputable def read (ζ : ℂ) (d : Digit q) : ℂ := ζ ^ d.val

/-- The digit word reads as the indicated complex row. -/
@[expose]
def Reads (ζ : ℂ) (u : Word q) (W : CyclicTime 24 → ℂ) : Prop :=
  ∀ i, W (Multiplicative.ofAdd i) = read ζ (u i)

theorem readable [NeZero q] (hζ : IsPrimitiveRoot ζ (5*q)) {W : CyclicTime 24 → ℂ}
    (h : IsRow (5*q) W) : ∃ u, Reads (q := q) ζ u W := by
  obtain ⟨e, he⟩ := row_exponents hζ h
  refine ⟨fun i => (e (Multiplicative.ofAdd i)).val, fun i => ?_⟩
  rw [read, ZMod.val_natCast_of_lt (e _).isLt, he]

theorem read_injective [NeZero q] (hζ : IsPrimitiveRoot ζ (5*q)) :
    Function.Injective (read (q := q) ζ) :=
  fun _ _ h => ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

theorem read_zero (ζ : ℂ) : read ζ (0 : Digit q) = 1 := by
  rw [read, ZMod.val_zero, pow_zero]

theorem read_add [NeZero q] (hζ : IsPrimitiveRoot ζ (5*q)) (x y : Digit q) :
    read ζ (x+y) = read ζ x * read ζ y := by
  rw [read, read, read, ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]

theorem read_difference [NeZero q] (hζ : IsPrimitiveRoot ζ (5*q)) (x y : Digit q) :
    read ζ (x-y) = read ζ x * star (read ζ y) := by
  have hn := hζ.ne_zero (NeZero.ne _)
  have hs : star (read ζ y) = (read ζ y)⁻¹ :=
    Boundary.star_eq_inv (NeZero.ne (5*q)) (Boundary.letter_pow hζ.pow_eq_one)
  have hy : read ζ y ≠ 0 := pow_ne_zero _ hn
  rw [hs, ← div_eq_mul_inv, eq_div_iff hy, ← read_add hζ, sub_add_cancel]

theorem read_fifth (hζ : IsPrimitiveRoot ζ (5*q)) (x : Digit q) :
    read ζ (5*x) = read ζ x ^ 5 := by
  rw [read, read, ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one]
  have he := ZMod.val_natCast (5*q) 5
  norm_cast at he
  rw [he, pow_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_right_comm]

theorem Reads.pure (hζ : IsPrimitiveRoot ζ (5*q))
    {u : Word q} {W : CyclicTime 24 → ℂ} (h : Reads ζ u W) (hu : Pure u) : IsRow 5 W := by
  intro i
  change W (Multiplicative.ofAdd i.toAdd) ^ 5 = 1
  rw [h, ← read_fifth hζ, hu _, read_zero]

end ConductorDescent.Pentagon
