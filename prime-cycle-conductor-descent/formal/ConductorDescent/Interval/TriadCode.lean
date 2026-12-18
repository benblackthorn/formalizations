module

public import ConductorDescent.Interval.TriadTables

/-!
# Coordinates on powers and zero

The logarithm of a product is computed modulo 728.
A sum is reduced to a single addition of one by removing
a common factor.
-/

public section

namespace ConductorDescent.Interval.Triad

universe u v

open Finset

/-- The 728 power indices and the distinguished index for zero. -/
structure K where
  /-- Power index, with 728 representing zero. -/
  val : ℕ
  bound : val ≤ 728

instance : DecidableEq K := fun x y =>
  if h : x.val = y.val then isTrue (by cases x; cases y; rw [K.mk.injEq]; exact h)
  else isFalse (fun e => h (congrArg K.val e))

/-- Power of the chosen generator, with exponent reduced modulo its period. -/
@[expose]
def power (i : ℕ) : K := ⟨i % 728, (Nat.mod_lt _ (by decide : 0 < 728)).le⟩

instance : Zero K := ⟨⟨728, le_rfl⟩⟩
instance : One K := ⟨power 0⟩

instance : Mul K :=
  ⟨fun x y => if x.val = 728 ∨ y.val = 728 then 0 else power (x.val + y.val)⟩

instance : Add K := ⟨fun x y =>
  if x.val = 728 then y else if y.val = 728 then x else
  let u := zech ((y.val + 728 - x.val) % 728)
  if u = 728 then 0 else power (x.val + u)⟩

instance : Neg K := ⟨fun x => x * power 364⟩
instance : Sub K := ⟨fun x y => x + -y⟩
instance : Inv K :=
  ⟨fun x => if x.val = 728 then 0 else power (728 - x.val)⟩

theorem eq_zero {x : K} : x.val = 728 ↔ x = 0 := by
  cases x
  simp only [show (0 : K) = ⟨728, le_rfl⟩ from rfl, K.mk.injEq]

theorem power_val {i : ℕ} (lt : i < 728) : (power i).val = i := Nat.mod_eq_of_lt lt

end ConductorDescent.Interval.Triad
