module

public import ConductorDescent.Interval.GramRamp
import Mathlib.Tactic.Ring

/-!
# A branch has a small positive denominator

Balance the three ramps by multiplying by the lengths of the
other two arms plus one. The norm of their sum with a suitable
multiple of the central root gives positivity of the determinant.
The upper bound follows by expansion around the three shortest
arms, avoiding a classification of the exceptional diagrams.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- The determinant expression, with a,b,c one more than the arm lengths. -/
@[expose]
def det (a b c : ℤ) : ℤ := a * b + b * c + c * a - a * b * c

theorem det_le {a b c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    det a b c ≤ 4 := by
  have x := sub_nonneg.mpr ha
  have y := sub_nonneg.mpr hb
  have z := sub_nonneg.mpr hc
  have eq : 4 - det a b c = (a - 2) * (b - 2) + (b - 2) * (c - 2) +
      (c - 2) * (a - 2) + (a - 2) * (b - 2) * (c - 2) := by
    rw [det]
    ring
  rw [← sub_nonneg, eq]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg x y) (mul_nonneg y z))
    (mul_nonneg z x)) (mul_nonneg (mul_nonneg x y) z)

namespace Data

variable {A : Data I} {u z x y w : V I} {S T U W : Finset (V I)}

private theorem ramp_form (A : Data I) (a b c : ℤ) (z x y w : V I)
    (nz : A.B z z = 2) (nx : A.B x x = (a - 1) * a)
    (ny : A.B y y = (b - 1) * b) (nw : A.B w w = (c - 1) * c)
    (zx : A.B z x = -(a - 1)) (zy : A.B z y = -(b - 1)) (zw : A.B z w = -(c - 1))
    (xy : A.B x y = 0) (yw : A.B y w = 0) (xw : A.B x w = 0) :
    let V := (a * b * c) • z + (b * c) • x + (c * a) • y + (a * b) • w
    A.B V V = a * b * c * det a b c := by
  dsimp only
  rw [A.norm_add, A.norm_add, A.norm_add]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    nz, nx, ny, nw, zx, zy, zw, xy, yw, xw, det]
  ring

theorem branch_det (s : A.Simple u S)
    (a : A.Arm S z T x) (b : A.Arm S z U y) (c : A.Arm S z W w)
    (tu : Disjoint T U) (uw : Disjoint U W) (wt : Disjoint W T) :
    0 < det (T.card + 1) (U.card + 1) (W.card + 1) := by
  obtain ⟨r, hr⟩ := a.ramp s
  obtain ⟨q, hq⟩ := b.ramp s
  obtain ⟨v, hv⟩ := c.ramp s
  let i : ℤ := T.card + 1
  let j : ℤ := U.card + 1
  let k : ℤ := W.card + 1
  let N := (i * j * k) • z + (j * k) • r + (k * i) • q + (i * j) • v
  have pi : 0 < i := by unfold i; omega
  have pj : 0 < j := by unfold j; omega
  have pk : 0 < k := by unfold k; omega
  have positive : 0 < A.B u N := by
    simp only [N, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos pi pj) pk) (s.above a.parent))
      (mul_nonneg (mul_pos pj pk).le hr.2.1))
      (mul_nonneg (mul_pos pk pi).le hq.2.1))
      (mul_nonneg (mul_pos pi pj).le hv.2.1)
  have active : 0 < A.B N N := lt_of_le_of_ne (A.pos _) (by
    intro e
    rw [A.symm, A.radical e.symm, LinearMap.zero_apply] at positive
    exact lt_irrefl _ positive)
  have eq : A.B N N = i * j * k * det i j k :=
    ramp_form A i j k z r q v (s.norm a.parent)
      (by simpa [i] using hr.2.2.2) (by simpa [j] using hq.2.2.2)
      (by simpa [k] using hv.2.2.2) (by simpa [i] using hr.2.2.1)
      (by simpa [j] using hq.2.2.1) (by simpa [k] using hv.2.2.1)
      (hr.orthogonal hq s a b tu) (hq.orthogonal hv s b c uw) (hr.orthogonal hv s a c wt.symm)
  rw [eq] at active
  exact pos_of_mul_pos_right active (mul_pos (mul_pos pi pj) pk).le

end Data

end ConductorDescent.Interval.Gram
