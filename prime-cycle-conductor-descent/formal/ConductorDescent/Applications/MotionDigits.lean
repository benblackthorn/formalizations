module

public import ConductorDescent.Applications.MotionBinary
public import ConductorDescent.Applications.MotionAffine
public import ConductorDescent.Applications.MotionMoment
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.RatioOrder
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero digit solution at a fixed pivot

At an anchor of exact conductor the first digits cannot vanish
identically. The pivot letter gives a prescribed zero on the
first moving mask.
-/

public section

namespace ConductorDescent.Motion

/-- A binary frame with an anchor of exact conductor and one fixed letter. -/
structure Gauge (S T : Finset (ZMod 29)) (s : ℤ) (i : ZMod 29) (n : ℕ)
    (A B : CyclicTime 29 → ℂ) : Prop where
  frame : Frame A B (signed S 1) (signed T s) (5 ^ (n + 1))
  pivot : A (Multiplicative.ofAdd i) = 1
  first : rowConductor A = 5 ^ (n + 1)
  second : rowConductor B = 5 ^ (n + 1)

/-- A nonzero digit solution to the directed moments and the full pencil. -/
structure Digits (S T : Finset (ZMod 29)) (s : ℤ) (i : ZMod 29) (u v : ResidueWord) : Prop where
  pivot : u (Multiplicative.ofAdd i) = 0
  first : ∃ j, u j ≠ 0
  second : ∃ j, v j ≠ 0
  moments : ∀ k, k = 1 ∨ k = 2 ∨ k = 3 → Moments (signed S 1) (signed T s) u v k
  pencil : Pencil (signed S 1) (signed T s) u v

variable {n : ℕ} {A B : CyclicTime 29 → ℂ} {S T : Finset (ZMod 29)} {s : ℤ} {i : ZMod 29}

private theorem nonzero (hc : rowConductor A = 5 ^ (n + 1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (5 ^ (n + 1))) (e : CyclicTime 29 → Fin (5 ^ (n + 1)))
    (he : ∀ j, A j = ζ ^ (e j).val) : ∃ j, ((e j).val : ZMod 5) ≠ 0 := by
  by_contra! hz
  have ha : IsRow (5 ^ n) A := by
    intro j
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (hz j)
    change A j ^ (5 ^ n) = 1
    rw [he, hk, ← pow_mul, Nat.mul_right_comm, ← pow_succ', pow_mul, hζ.pow_eq_one, one_pow]
  have hd := conductor_dvd_alphabet ha
  rw [hc] at hd
  exact Nat.not_dvd_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)) hd

theorem Gauge.digits (h : Gauge S T s i n A B) : ∃ u v, Digits S T s i u v := by
  have hζ := Boundary.root_primitive (5 ^ (n + 1)) (by positivity)
  obtain ⟨e, he⟩ := row_exponents hζ h.frame.first
  obtain ⟨g, hg⟩ := row_exponents hζ h.frame.second
  refine ⟨fun j => (e j).val, fun j => (g j).val, ?_, nonzero h.first hζ e he,
    nonzero h.second hζ g hg, fun _ hk => h.frame.moments hζ e g he hg hk,
    h.frame.pencil hζ e g he hg⟩
  have hx := (he _).symm.trans h.pivot
  have ht := (hζ.pow_eq_one_iff_dvd _).mp hx
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans ht)

end ConductorDescent.Motion
