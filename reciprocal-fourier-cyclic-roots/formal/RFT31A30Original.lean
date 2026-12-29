module

public import RFT31A30Power

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- These two powers cannot lie on C·(T²−1)+A·T=0 with A≠0.
This also treats C=0 and the first root being ±1. -/
theorem no_pair30 {v C A : ℂ} (nv : v ≠ 0) (hv : v^78=1)
    (hA : A ≠ 0) (h : root31 C A (-C) v) (g : root31 C A (-C) (v^29)) :
    False := by
  unfold root31 at h g
  have n : C ≠ 0 := by
    intro z
    apply mul_ne_zero hA nv
    linear_combination h - (v^2-1)*z
  have h30 : v*v^29+1 ≠ 0 := by
    intro hbad
    have e : v^30 = -1 := by
      rw [pow_succ' v 29]
      linear_combination hbad
    have c : (v^30)^13=1 := by
      rw [← pow_mul]
      change v^(78*5)=1
      rw [pow_mul,hv,one_pow]
    rw [e] at c
    norm_num at c
  have r : C*(v-v^29)*(v*v^29+1)=0 := by
    linear_combination (v^29)*h - v*g
  have d := (mul_eq_zero.mp r).resolve_right h30
  have eq : v = v^29 := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left n)
  have a : v^28=1 := by
    apply mul_left_cancel₀ nv
    rw [← pow_succ',mul_one]
    exact eq.symm
  have t : v^2=1 := by
    calc
      v^2 = (v^78)^5*v^2 := by rw [hv,one_pow,one_mul]
      _ = (v^28)^14 := by rw [← pow_mul,← pow_add,← pow_mul]
      _ = 1 := by rw [a,one_pow]
  apply mul_ne_zero hA nv
  linear_combination h - C*t

/-- No auxiliary mask enumeration, ordering hypothesis, or
restriction on the positive exponent witnessing torsion. -/
theorem avoids_A30 : Avoids p30A := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨_,nv,tv⟩ := torsion_phase hq hz
  have hy := (fourier_square hω).pow_eq_one
  have hA : (mass S tgt : ℂ) ≠ 0 := by exact_mod_cast mass_ne S tgt hs hl
  have e := (residual_A30 hq hω nv S tgt).symm.trans hzero
  let C := slope30 (ω^2) S
  let v := q^3*z
  have h : root31 C (mass S tgt : ℂ) (-C) v := by
    change (mass S tgt : ℂ)+(v-v⁻¹)*C=0 at e
    unfold root31
    linear_combination v*e + C*mul_inv_cancel₀ nv
  have hv := order30 hy tv S hA h
  exact no_pair30 nv hv hA h (second_root30 hy hv S (mass S tgt) h)

end RFT31.OriginalSix.Pilot
