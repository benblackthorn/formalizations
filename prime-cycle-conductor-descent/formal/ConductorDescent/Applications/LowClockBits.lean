module

public import ConductorDescent.Applications.LowDirections

/-!
# Reading the time signature in parallel

Test that the identity gives the unique minimum among the nine
square units, or verify repetition after three powers of four
at each of the units.
-/

public section

namespace ConductorDescent.Nineteen.Low.Check

open OddCatalog Nineteen.Columns SignedKeys

/-- The eighteen bits formed by the zero-bin classes. -/
@[expose]
def signature (b : Bank) (a j : ℕ) :=
  let f := hit b 0 ((a * 4^(j/2))%19)
  if j%2 = 0 then f 0 ||| f 3 else f 1 ||| f 2

/-- Compare the identity with the eight other square units. -/
@[expose]
def free (b : Bank) := every (fun j =>
  gt (signature b (4^(j+1))) (signature b 1) 18) 8

/-- Agreement after three steps at every time unit under consideration. -/
@[expose]
def repeatMask (b : Bank) := every (fun j =>
  let f := signature b (4^j)
  let g := signature b (7*4^j)
  flip (gt f g 18 ||| gt g f 18)) 9

variable {b : Bank} {i : ℕ}

theorem signature_value (h : Valid b i) (a : ℕ) :
    value (signature b a) 18 i = score (row b i) a := by
  apply rank_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [signature, stripe, apply_ite (Nat.testBit · i), Nat.testBit_or, Bool.or_eq_true,
    hit_bit h _ _ (by decide : 0 < 5), hit_bit h _ _ (by decide : 1 < 5),
    hit_bit h _ _ (by decide : 2 < 5), hit_bit h _ _ (by decide : 3 < 5),
    ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    ite_eq_iff, decide_eq_true_eq]

private theorem other : ∀ a ∈ times, a ≠ 1 → ∃ j : Fin 8, (4 : ZMod 19)^(j.val+1) = a := by
  decide +kernel

private theorem powers : ∀ j : Fin 8, (4 : ZMod 19)^(j.val+1) ∈ times ∧
    (4 : ZMod 19)^(j.val+1) ≠ 1 := by decide +kernel

theorem free_bit (h : Valid b i) : (free b).testBit i = true ↔ Free (row b i) := by
  rw [free, every_bit h.1]
  simp only [polarity h.1, signature_value h, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · intro hh a ha hn
    obtain ⟨j, rfl⟩ := other _ ha hn
    exact hh _ j.isLt
  intro hh j hj
  obtain ⟨h₁, h₂⟩ := powers ⟨j, hj⟩
  exact hh _ h₁ h₂

theorem repeated_ok (h : Valid b i) (ht : (repeatMask b).testBit i = true) :
    Repeated (row b i) := by
  have hall : ∀ a ∈ times, ∃ j : Fin 9, (4 : ZMod 19)^j.val = a := by decide +kernel
  intro a ha
  obtain ⟨j, rfl⟩ := hall _ ha
  rw [repeatMask, every_bit h.1] at ht
  have hj := ht _ j.isLt
  rw [flip_bit h.1, Bool.not_eq_true', Nat.testBit_or, ← Bool.not_eq_true,
    Bool.or_eq_true, polarity h.1, polarity h.1] at hj
  simp only [signature_value h, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hj
  omega

end ConductorDescent.Nineteen.Low.Check
