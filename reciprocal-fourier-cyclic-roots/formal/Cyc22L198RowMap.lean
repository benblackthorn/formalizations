module

public import Cyc22L198Conditions

public section

namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

theorem map_base : stretch c (varAt .base) = epsVar := by
  rw [pushSlot, factor, map_one, one_mul]; rfl

theorem map_radial :
    stretch c (varAt .radial) =
      -(algebraMap ℂ Ambient (alpha c) * algebraMap ℂ Ambient (beta c)) * gVar := by
  rw [pushSlot, factor, map_neg, map_mul]; rfl

theorem map_time (i : G) :
    stretch c (varAt (.time i)) = algebraMap ℂ Ambient (alpha c) * position i :=
  pushSlot c (.time i)

theorem map_first (i : G) :
    stretch c (varAt (.first i)) = algebraMap ℂ Ambient (beta c) * reciprocal (.inl i) :=
  pushSlot c (.first i)

theorem map_second (j : G) :
    stretch c (varAt (.second j)) = algebraMap ℂ Ambient (beta c) * reciprocal (.inr j) :=
  pushSlot c (.second j)

theorem map_frequency (j : G) :
    stretch c (fwd zeta (fun i => varAt (.time i)) j) =
      algebraMap ℂ Ambient (alpha c) * movingForm (.inr j) := by
  change stretch c (∑ i : G, algebraMap ℂ Poly (phase zeta j i) * varAt (.time i)) =
    algebraMap ℂ Ambient (alpha c) *
      ∑ i : G, algebraMap ℂ Ambient (phase zeta j i) * position i
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, (stretch c).commutes, map_time, mul_left_comm]

theorem map_dual (i : G) :
    stretch c (dual zeta (fun j => varAt (.second j)) i) =
      algebraMap ℂ Ambient (beta c) * dual zeta (fun j => reciprocal (.inr j)) i := by
  unfold dual
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, (stretch c).commutes, map_second, mul_left_comm]

/-- Scalar relating the chart equations for each type of row. -/
@[expose] def gain : Row → ℂ
  | .normalize => alpha c
  | .conormal => beta c
  | .time _ => alpha c * beta c
  | .freq _ => alpha c * beta c
  | .annihilate _ => beta c

theorem gain_ne (r : Row) : gain c r ≠ 0 := by
  cases r with
  | normalize => exact c.nzX
  | conormal => exact c.nzD
  | time i => exact mul_ne_zero c.nzX c.nzD
  | freq j => exact mul_ne_zero c.nzX c.nzD
  | annihilate i => exact c.nzD

private theorem scaled (A B x y g v : Ambient) :
    (A*x)*(B*y) - (-(A*B)*g)*v = (A*B)*(x*y - g*(-v)) := by
  rw [mul_mul_mul_comm A x B y, mul_sub, neg_mul, neg_mul, mul_assoc (A*B) g v,
    mul_neg, mul_neg]

theorem row_map (r : Row) :
    stretch c (equation c r) = algebraMap ℂ Ambient (gain c r) * conditions c r := by
  cases r with
  | normalize =>
    rw [equation, map_sub, map_time, (stretch c).commutes, gain, conditions, mul_sub, mul_one]
  | conormal =>
    rw [equation, map_sub, map_first, (stretch c).commutes, gain, conditions, mul_sub, mul_one]
  | time i =>
    rw [equation, map_sub, map_mul, map_time, map_first, map_mul, map_radial, map_add,
      map_one, map_mul, map_base, (stretch c).commutes, gain, map_mul, conditions,
      position_read, speed_time, scaled]
  | freq j =>
    rw [equation, map_sub, map_mul, map_frequency, map_second, map_mul, map_radial,
      map_add, map_neg, map_one, map_mul, map_base, (stretch c).commutes, gain,
      map_mul, conditions, speed_frequency, scaled]
  | annihilate i =>
    rw [equation, map_add, map_first, map_dual, gain, dual_read, mul_add]

end
end RF.CyclicRootRoles.At22.FixChart
