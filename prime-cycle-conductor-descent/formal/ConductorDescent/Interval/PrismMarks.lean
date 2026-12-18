module

public import ConductorDescent.Interval.PrismBuilt

/-!
# A second trace test for the two equal binary rows

At each nonzero frequency the product of two marked entries,
one in reverse, is determined up to the same multiplier as
the power of a single marked entry.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Shape with two slots in each grade on both rows. -/
@[expose]
def equal : Shape := ((0,1,1),(0,1,1))

theorem sparse : Sparse (counts (0,1,1) 1) := by unfold Sparse; decide

/-- Product multiplier and numerator for different rows. -/
@[expose]
def between (a b : R × R) : R × R :=
  let t := power a + power b
  (t, -(56-t) * (a.1*b.2))

private theorem transfer {a b x y : R × R}
    (s : power x + power y + (power a + power b) = 56)
    (l : a.1*x.2 + b.1*y.2 = 0) (r : x.1*a.2 + y.1*b.2 = 0) :
    (between a b).1 * (x.1*y.2) = (between a b).2 := by
  simp only [between, ← s, add_sub_cancel_right, power]
  calc
    _ = a.1*y.2*(x.1*a.2) + b.2*x.1*(b.1*y.2) := by ring
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_left r, eq_neg_of_add_eq_zero_right l]
      ring

variable {A B : Grid} {D E : Strip}

theorem exchange (h : Diagram A B D E equal) (j : Fin 7) (nj : j ≠ 0) :
    let p := between (entry A 1 j) (entry B 1 j)
    p.1 * (direct A 0 j * reverse B 0 j) = p.2 := by
  obtain ⟨l,r,s⟩ := linked h sparse sparse j nj
  exact transfer (a := entry A 1 j) (b := entry B 1 j)
    (x := entry A 0 j) (y := entry B 0 j) s l r

/-- Relative time populations for products between the two rows. -/
@[expose]
noncomputable def overlaps (A B : Grid) (t : Nine.Three) : ℕ :=
  ∑ c, ∑ y, A y (join 0 c) * B (t⁻¹*y) (join 0 c)

theorem sum_overlaps (h : Diagram A B D E equal) : ∑ t, overlaps A B t = 25 := by
  have sites (t : Fin 7) :
      (∑ y, A y (join 0 t)) = (if t = 0 then 1 else 2) ∧
      (∑ y, B y (join 0 t)) = (if t = 0 then 1 else 2) := by
    have l := h.left.full (join 0 t)
    have r := h.right.full (join 0 t)
    have e : join 0 t = 0 ↔ t = 0 := (by decide : ∀ i, join 0 i = 0 ↔ i = 0) t
    simp only [grade_join,e] at l r
    change _ = 2 at l r
    split_ifs at * <;> omega
  simp only [overlaps]
  rw [sum_comm]
  have eq (c : Fin 7) :
      ∑ t : Nine.Three, ∑ y, A y (join 0 c) * B (t⁻¹*y) (join 0 c) =
        (if c = 0 then 1 else 2) * (if c = 0 then 1 else 2) := by
    rw [sum_comm, ← congrArg₂ (· * ·) (sites c).1 (sites c).2, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulRight y))
      (fun z => B z (join 0 c)))
  simp only [eq, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  decide

theorem value_overlaps (A B : Grid) :
    ∑ c, value A 0 c * dual B 0 c = ∑ t, tau t * (overlaps A B t : R) := by
  simp only [overlaps,Nat.cast_sum,Nat.cast_mul,value,dual,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [← Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulRight y))]
  refine sum_congr rfl fun z _ => ?_
  have e : tau (z⁻¹*y) = tau y * tau z⁻¹ := by
    rw [← tau_div, mul_inv_rev, inv_inv]
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, e,
    mul_inv_rev, inv_inv, mul_right_comm y⁻¹ z y, inv_mul_cancel, one_mul]
  ring

end ConductorDescent.Interval.Prism
