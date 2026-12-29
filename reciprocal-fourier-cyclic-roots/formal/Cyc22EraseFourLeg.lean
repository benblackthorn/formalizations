module

public import Cyc22EraseFourDivide

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- The numerator at the common corner was cleared before any
modular reduction. These factors are still integral, over ℤ[X]. -/
@[expose] def geom : ℕ → P
  | 0 => 0
  | n+1 => geom n * X + 1

/-- Triangular number polynomial obtained by summing the preceding integers. -/
@[expose] def tri : ℕ → P
  | 0 => 0
  | n+1 => tri n + n

theorem power (n : ℕ) : (X : P)^n = 1 + B * geom n := by
  induction n with
  | zero => rw [pow_zero, geom, mul_zero, add_zero]
  | succ n ih => rw [pow_succ, ih, geom]; unfold B; ring

theorem binomial (r : P) (n : ℕ) :
    ∃ z : P, (1+r)^n = 1 + (n:P)*r + tri n*r^2 + r^3*z := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero, tri, Nat.cast_zero]; ring⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨tri n + z + r*z, ?_⟩
    rw [pow_succ,h,tri,Nat.cast_succ]
    ring

/-- Difference of two natural position representatives in the polynomial ring. -/
@[expose] def lin (h v : Key) : P := (h.val:P) - (v.val:P)
/-- Difference of the triangular numbers at the two positions. -/
@[expose] def sqr (h v : Key) : P := tri h.val - tri v.val

/-- Column expansion through the linear displacement term with quadratic remainder. -/
@[expose] def col (m : ℕ) (h v : Key) (z : P) : P :=
  lin h v + B * (geom m * sqr h v + B*z)

theorem leg_factor (m : ℕ) (h v : Key) :
    ∃ z : P, leg m h v = (B * geom m) * col m h v z := by
  obtain ⟨a,ha⟩ := binomial (B * geom m) h.val
  obtain ⟨b,hb⟩ := binomial (B * geom m) v.val
  refine ⟨(geom m)^2 * (a-b), ?_⟩
  rw [leg, pow_mul, pow_mul, power m, ha, hb]
  unfold col lin sqr
  ring

/-- Chosen polynomial remainder in the factorization of a leg. -/
@[expose] def rem (m : ℕ) (h v : Key) : P := Classical.choose (leg_factor m h v)

theorem leg_eq (m : ℕ) (h v : Key) :
    leg m h v = B * geom m * col m h v (rem m h v) :=
  Classical.choose_spec (leg_factor m h v)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
