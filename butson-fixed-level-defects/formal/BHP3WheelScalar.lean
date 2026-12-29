module

public import BHP3WheelKrylov


public section

/- Recover the common commutant directly from the two signed minors.
No diagonalization, normality or residue lift enters this step. -/
namespace BHP3Rect.Wheel
open BHP3Minor.Lift

variable {K : Type*} [Field K] {A B : Raw K}

private theorem constraints {c b d : K}
    (h : B * form A c b d = form A c b d * B) (j : Fin 3) :
    b * entry A B j + d * entry (A*A) B j = 0 := by
  simp only [form, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one] at h
  have k := congrArg (fun M : Raw K => M 0 j) h
  change c * B 0 j + b * (B*A) 0 j + d * (B*(A*A)) 0 j =
    c * B 0 j + b * (A*B) 0 j + d * ((A*A)*B) 0 j at k
  unfold entry
  linear_combination k

theorem only_scalars (hp : pivot A ≠ 0) (hm : delta A B ≠ 0) (T : Raw K) :
    A*T = T*A ∧ B*T = T*B ↔ ∃ c : K, T = c • (1 : Raw K) := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨c,b,d,hs⟩ := span_three ha hp
    have h : B * form A c b d = form A c b d * B := by
      rw [← hs, Matrix.mul_smul, Matrix.smul_mul, hb]
    have p := constraints h 1
    have q := constraints h 2
    have eb : b * delta A B = 0 := by
      unfold delta
      linear_combination entry (A*A) B 2 * p - entry (A*A) B 1 * q
    have ed : d * delta A B = 0 := by
      unfold delta
      linear_combination entry A B 1 * q - entry A B 2 * p
    rw [form, (mul_eq_zero.mp eb).resolve_right hm, (mul_eq_zero.mp ed).resolve_right hm,
      zero_smul, zero_smul, add_zero, add_zero] at hs
    refine ⟨(pivot A)⁻¹ * c,?_⟩
    have k := congrArg (fun M : Raw K => (pivot A)⁻¹ • M) hs
    change (pivot A)⁻¹ • (pivot A • T) = (pivot A)⁻¹ • (c • (1 : Raw K)) at k
    rw [smul_smul, inv_mul_cancel₀ hp, one_smul, smul_smul] at k
    exact k
  · rintro ⟨c,rfl⟩
    constructor <;> rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]

theorem scale_iff {s : K} (hs : s ≠ 0) (A T : Raw K) :
    (s • A)*T = T*(s • A) ↔ A*T = T*A := by
  rw [Matrix.smul_mul, Matrix.mul_smul]
  constructor
  · intro h
    have k := congrArg (fun M : Raw K => s⁻¹ • M) h
    change s⁻¹ • (s • (A*T)) = s⁻¹ • (s • (T*A)) at k
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using k
  · intro h
    rw [h]

end BHP3Rect.Wheel
