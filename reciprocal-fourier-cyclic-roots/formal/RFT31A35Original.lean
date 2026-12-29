module

public import RFT31A34Trace
public import RFT31A35Labels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Family 35 slope multiplied by the difference of the two colour powers. -/
def coefficient35 (u : ℂ) (S : Mask) (b : Bool) (y : ℂ) : ℂ :=
  (u^2-u)*slope35 y S b

theorem coefficient_eq35 (u : ℂ) (S : Mask) (b : Bool) (y : ℂ) :
    coefficient35 u S b y =
      coefficient34 u S b y -
        (coefficient34 u (shaded33 S) b y + coefficient34 u (shaded33 S) b y) := by
  unfold coefficient35 coefficient34
  rw [signed_sum35,mul_sub,mul_add]

/-- Reuse a four-term trace only at the same u and the same y, once
for S and once for its odd submask, independently for each back bit. -/
theorem trace_data35 (u : ℂ) {y : ℂ} (h : y^13=1) (S : Mask) (b : Bool) :
    TraceData34 u y (coefficient35 u S b) := by
  have f := trace_data34 u h S b
  have g := trace_data34 u h (shaded33 S) b
  constructor
  · intro z w x hu hy
    rw [coefficient_eq35,coefficient_eq35]
    have e := g.path z w x hu hy
    exact (f.path z w x hu hy).sub (e.add e)
  · simp only [coefficient_eq35,f.third,g.third]
  · simp only [coefficient_eq35,f.ninth,g.ninth]
  · simp only [coefficient_eq35]
    linear_combination f.trace-2*g.trace

theorem avoids_A35 : Avoids p35A := by
  intro q ω z hq hω hz S hs hl tgt hzero
  obtain ⟨n,hn,ez⟩ := hz
  have ti : ∃ m : ℕ, 0<m ∧ (z⁻¹)^m=1 :=
    ⟨n,hn,by rw [inv_pow,ez,inv_one]⟩
  obtain ⟨_,nt,tt⟩ := torsion_phase hq ti
  have hu := (original_cubic hq).pow_eq_one
  have hω' : IsPrimitiveRoot (ω^25) 26 := hω.pow_of_coprime 25 (by decide)
  have hy := (fourier_square hω').pow_eq_one
  have hA : (mass S tgt : ℂ) ≠ 0 := by exact_mod_cast mass_ne S tgt hs hl
  have e := (residual_A35 hq hω nt S tgt).symm.trans hzero
  refine four_zero34 (trace_data35 (q^4) hy S false) (trace_data35 (q^4) hy S true)
    hu hy nt tt hA ?_
  have hd : (q^4)^2-q^4 = skew31 q :=
    congrArg (fun a : ℂ => a-q^4) (pow_mul q 4 2).symm
  unfold root31 coefficient35
  rw [hd]
  linear_combination (q^3*z⁻¹)*e -
    (skew31 q*slope35 ((ω^25)^2) S true)*mul_inv_cancel₀ nt

end RFT31.OriginalSix.Pilot
