module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

public section

/- Original mixed Fourier labels (j,k).  No project dependencies. -/
noncomputable section

namespace BHT10.Physical

variable {K : Type*} [Field K]

/-- Reflect the second coordinate about the first coordinate. -/
@[expose] def R (x : K × K) : K × K := (x.1, 2 * x.1 - x.2)

/-- Reflect the first reciprocal in the second, using the convention that zero inverts to zero. -/
@[expose] def S (x : K × K) : K × K := ((2 * x.2⁻¹ - x.1⁻¹)⁻¹, x.2)

/-- Apply the ordinary reflection followed by the reciprocal reflection. -/
@[expose] def T (x : K × K) : K × K := S (R x)

theorem R_invol (x : K × K) : R (R x) = x := by
  rcases x with ⟨j, k⟩
  simp [R]

theorem S_invol (x : K × K) : S (S x) = x := by
  rcases x with ⟨j, k⟩
  simp [S]

theorem fixed (j : K) : T (j, j) = (j, j) := by
  simp only [T, R, S, two_mul, add_sub_cancel_right, inv_inv]

/- Each exceptional component has one nonzero parameter. -/
/-- Nonzero field parameter for an exceptional triple or a regular ray. -/
abbrev NZ (K : Type*) [Field K] := {j : K // j ≠ 0}

/-- Three exceptional sites cycled by the composed reflections when the parameter is nonzero. -/
@[expose] def arm (j : K) (i : Fin 3) : K × K :=
  if i = 0 then (j, 0) else if i = 1 then (0, 2 * j) else (-j, 2 * (-j))

private theorem double_inv (h2 : (2 : K) ≠ 0) {j : K} (hj : j ≠ 0) :
    2 * (2 * j)⁻¹ = j⁻¹ := by
  apply mul_right_cancel₀ (mul_ne_zero h2 hj)
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero h2 hj), mul_left_comm j⁻¹,
    inv_mul_cancel₀ hj]

theorem arm_step (h2 : (2 : K) ≠ 0) (j : NZ K) (i : Fin 3) :
    T (arm j.val i) = arm j.val (i + 1) := by
  have h := double_inv h2 j.property
  fin_cases i
  · change T (j.val, 0) = (0, 2 * j.val)
    simp only [T, R, S, sub_zero, h, sub_self, inv_zero]
  · change T (0, 2 * j.val) = (-j.val, 2 * (-j.val))
    simp only [T, R, S, mul_zero, zero_sub, inv_zero, sub_zero, inv_neg,
      mul_neg, h, inv_inv]
  · change T (-j.val, 2 * (-j.val)) = (j.val, 0)
    simp only [T, R, S, sub_self, inv_zero, mul_zero, zero_sub, inv_neg, neg_neg,
      inv_inv]

/-- Regular ray slopes excluding zero, one and two. -/
abbrev Slope (K : Type*) [Field K] := {r : K // r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2}
/-- Nonzero field multipliers other than the two signs. -/
abbrev Scale (K : Type*) [Field K] := {u : K // u ≠ 0 ∧ u ≠ 1 ∧ u ≠ -1}

private theorem plus_ne (u : Scale K) : u.val + 1 ≠ 0 := by
  intro e
  apply u.property.2.2
  calc
    u.val = (u.val + 1) - 1 := by ring
    _ = -1 := by rw [e, zero_sub]

/-- Convert a regular slope `r` to its radial multiplier `2/r-1`. -/
@[expose] def scaleOf (h2 : (2 : K) ≠ 0) (r : Slope K) : Scale K := by
  have e : (2 / r.val - 1 + 1) * r.val = 2 := by
    rw [sub_add_cancel, div_mul_cancel₀ _ r.property.1]
  refine ⟨2 / r.val - 1, ?_, ?_, ?_⟩
  · intro z
    rw [z, zero_add, one_mul] at e
    exact r.property.2.2 e
  · intro z
    rw [z, show (1 : K) + 1 = 2 by ring] at e
    exact r.property.2.1 (mul_left_cancel₀ h2 (e.trans (mul_one _).symm))
  · intro z
    rw [z, neg_add_cancel, zero_mul] at e
    exact h2 e.symm

/-- Recover the slope `2/(u+1)` from its radial multiplier. -/
def slopeOf (h2 : (2 : K) ≠ 0) (u : Scale K) : Slope K := by
  have e := div_mul_cancel₀ (2 : K) (plus_ne u)
  refine ⟨2 / (u.val + 1), div_ne_zero h2 (plus_ne u), ?_, ?_⟩
  · intro z
    rw [z, one_mul] at e
    apply u.property.2.1
    calc
      u.val = (u.val + 1) - 1 := by ring
      _ = 1 := by rw [e]; ring
  · intro z
    rw [z] at e
    have q := mul_left_cancel₀ h2 (e.trans (mul_one _).symm)
    apply u.property.1
    calc
      u.val = (u.val + 1) - 1 := by ring
      _ = 0 := by rw [q, sub_self]

/-- Bijection between regular slopes and nonzero multipliers other than the two signs. -/
@[expose] def scaleEquiv (h2 : (2 : K) ≠ 0) : Slope K ≃ Scale K where
  toFun := scaleOf h2
  invFun := slopeOf h2
  left_inv r := by
    apply Subtype.ext
    change 2 / (2 / r.val - 1 + 1) = r.val
    rw [sub_add_cancel]
    exact (div_eq_iff (div_ne_zero h2 r.property.1)).2
      (by rw [mul_comm, div_mul_cancel₀ _ r.property.1])
  right_inv u := by
    apply Subtype.ext
    change 2 / (2 / (u.val + 1)) - 1 = u.val
    have e : 2 / (2 / (u.val + 1)) = u.val + 1 :=
      (div_eq_iff (div_ne_zero h2 (plus_ne u))).2
        (by rw [mul_comm, div_mul_cancel₀ _ (plus_ne u)])
    rw [e, add_sub_cancel_right]

theorem ray_step {j r u : K} (hj : j ≠ 0) (hr : r ≠ 0) (hu : u ≠ 0)
    (h : (u + 1) * r = 2) : T (j, r * j) = (u * j, r * (u * j)) := by
  have hk : 2 * j - r * j = r * (u * j) := by
    calc
      _ = ((u + 1) * r) * j - r * j := by rw [h]
      _ = _ := by ring
  have hq : 2 * (r * (u * j))⁻¹ - j⁻¹ = (u * j)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hr (mul_ne_zero hu hj))
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hr (mul_ne_zero hu hj)),
      mul_one, mul_left_comm j⁻¹ r, mul_left_comm j⁻¹ u, inv_mul_cancel₀ hj,
      mul_one, mul_left_comm (u * j)⁻¹ r, inv_mul_cancel₀ (mul_ne_zero hu hj), mul_one]
    calc
      _ = (u + 1) * r - r * u := by rw [h]
      _ = _ := by ring
  change ((2 * (2 * j - r * j)⁻¹ - j⁻¹)⁻¹, 2 * j - r * j) = _
  rw [hk, hq, inv_inv]

end BHT10.Physical
