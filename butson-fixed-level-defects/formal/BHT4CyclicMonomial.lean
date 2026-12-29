module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Int

import Mathlib.Tactic.Ring

/- The calculation uses integer exponent laws in the field. It requires
   no choice of phases, logarithms, embeddings or valuations. -/
namespace BHP3CRT.Cyclic

/-- Half the sum of squared pairwise differences of three integer exponents. -/
@[expose] public def quad (a b c : ℤ) : ℤ :=
  a^2 + b^2 + c^2 - a*b - b*c - c*a

public theorem quad_pos {a b c : ℤ} (h : ¬(a = b ∧ b = c)) :
    0 < quad a b c := by
  have sq (u : ℤ) : 0 ≤ u^2 := by
    by_cases e : u = 0
    · rw [e]; decide
    · exact (sq_pos_iff.mpr e).le
  have dbl : 2 * quad a b c = (a-b)^2 + (b-c)^2 + (c-a)^2 := by unfold quad; ring
  have u := sq (a-b)
  have v := sq (b-c)
  have w := sq (c-a)
  by_cases e : a = b
  · have f : b ≠ c := fun f => h ⟨e,f⟩
    have pos : 0 < (b-c)^2 := sq_pos_iff.mpr (sub_ne_zero.mpr f)
    omega
  · have pos : 0 < (a-b)^2 := sq_pos_iff.mpr (sub_ne_zero.mpr e)
    omega

variable {L : Type*} [Field L] {x y w v : L}

/-- Laurent monomial on three roots with an additional multiplicative factor. -/
@[expose] public def word (x y w v : L) (a b c : ℤ) : L :=
  x^a * y^b * w^c * v

private theorem collect (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0)
    (a b c i j k : ℤ) :
    word x y w v a b c ^ i * word y w x v a b c ^ j * word w x y v a b c ^ k =
      x^(a*i+c*j+b*k) * y^(b*i+a*j+c*k) * w^(c*i+b*j+a*k) * v^(i+j+k) := by
  unfold word
  simp only [mul_zpow, ← zpow_mul, zpow_add₀ hx, zpow_add₀ hy, zpow_add₀ hw, zpow_add₀ hv]
  ac_rfl

/-- The external factor cancels because the three powers sum to zero.
    The second and third powers are in the order c then b. -/
public theorem eliminate (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0)
    (a b c : ℤ) :
    word x y w v a b c ^ (2*a-b-c) * word y w x v a b c ^ (2*c-a-b) *
      word w x y v a b c ^ (2*b-c-a) =
        x^(3*quad a b c) * (x*y*w)^(-quad a b c) := by
  let i := 2*a-b-c
  let j := 2*c-a-b
  let k := 2*b-c-a
  have ex : a*i+c*j+b*k = 3*quad a b c + -quad a b c := by unfold i j k quad; ring
  have ey : b*i+a*j+c*k = -quad a b c := by unfold i j k quad; ring
  have ew : c*i+b*j+a*k = -quad a b c := by unfold i j k quad; ring
  have ev : i+j+k = 0 := by unfold i j k; ring
  rw [collect hx hy hw hv a b c i j k, ex, ey, ew, ev, zpow_zero, mul_one,
    zpow_add₀ hx, mul_zpow, mul_zpow]
  ring

private theorem torsion_power {n : ℤ} (h : x^n = 1) (i : ℤ) : (x^i)^n = 1 := by
  rw [← zpow_mul, mul_comm i n, zpow_mul, h, one_zpow]

private theorem joined {n : ℤ} (h : x^n = 1) (k : y^n = 1) (l : w^n = 1)
    (i j m : ℤ) : (x^i * y^j * w^m)^n = 1 := by
  simp only [mul_zpow, torsion_power h, torsion_power k, torsion_power l, one_mul]

/-- A single rotation, fixing the other factor, is enough. -/
public theorem flat (σ : L ≃+* L) (gx : σ x = y) (gy : σ y = w)
    (gw : σ w = x) (gv : σ v = v) (prod : (x*y*w)^10 = 1)
    (nt : ∀ n : ℕ, 0 < n → x^n ≠ 1)
    (a b c : ℤ) {n : ℕ} (hn : 0 < n) (h : word x y w v a b c ^ n = 1) :
    a = b ∧ b = c := by
  have hx : x ≠ 0 := by intro e; simp [e] at prod
  have hy : y ≠ 0 := by intro e; simp [e] at prod
  have hw : w ≠ 0 := by intro e; simp [e] at prod
  have hv : v ≠ 0 := by intro e; simp [word, e, zero_pow hn.ne'] at h
  have h0 : word x y w v a b c ^ (n : ℤ) = 1 := by rw [zpow_natCast, h]
  have h1 : word y w x v a b c ^ (n : ℤ) = 1 := by
    simpa only [word, map_zpow₀, map_mul, map_one, gx, gy, gw, gv] using congrArg σ h0
  have h2 : word w x y v a b c ^ (n : ℤ) = 1 := by
    simpa only [word, map_zpow₀, map_mul, map_one, gx, gy, gw, gv] using congrArg σ h1
  have elim := joined h0 h1 h2 (2*a-b-c) (2*c-a-b) (2*b-c-a)
  rw [eliminate hx hy hw hv] at elim
  have p10 : (x*y*w)^((10 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, prod]
  have killed : ((x*y*w)^(-quad a b c))^(10 : ℤ) = 1 :=
    torsion_power p10 _
  have ord : x^((3*quad a b c * 10) * (n : ℤ)) = 1 := by
    calc
      _ = ((x^(3*quad a b c))^(10 : ℤ))^(n : ℤ) := by rw [zpow_mul, zpow_mul]
      _ = ((x^(3*quad a b c) * (x*y*w)^(-quad a b c))^(10 : ℤ))^(n : ℤ) := by
        rw [mul_zpow, killed, mul_one]
      _ = ((x^(3*quad a b c) * (x*y*w)^(-quad a b c))^(n : ℤ))^(10 : ℤ) := by
        rw [← zpow_mul, mul_comm (10 : ℤ), zpow_mul]
      _ = 1 := by rw [elim, one_zpow]
  apply Classical.byContradiction
  intro bad
  have pos := quad_pos bad
  let e : ℤ := 3*quad a b c * 10 * (n : ℤ)
  have ep : 0 < e := by
    unfold e
    exact mul_pos (by omega) (by omega)
  apply nt e.toNat (by omega)
  rw [← zpow_natCast, Int.toNat_of_nonneg ep.le]
  exact ord

end BHP3CRT.Cyclic
