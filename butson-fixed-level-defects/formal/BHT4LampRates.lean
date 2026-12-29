module

public import BHT4CyclicFrame
public import BHT4AngularFaithful
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Mul

public section

/- A coordinate speed is recovered from the imaginary part at the
   identity. Products and inverses here are only circle-valued curves,
   each with value exactly 1 at 0. -/
namespace BHT4Block.Velocity

open BHP3CRT.Cubic.Quintic.Phases BHP3Rect.Spectrum.Listed

/-- A circle path starts at one with the prescribed angular velocity. -/
@[expose] def Runs (f : ℝ → Circle) (v : ℝ) : Prop :=
  f 0 = 1 ∧ HasDerivAt (fun t => (f t : ℂ)) ((v : ℂ) * Complex.I) 0

theorem runs_of_deriv {f : ℝ → Circle} {w : ℂ} (start : f 0 = 1)
    (d : HasDerivAt (fun t => (f t : ℂ)) w 0) : Runs f w.im := by
  have unit : (fun t => (f t : ℂ)) * (fun t => star (f t : ℂ)) =
      (fun _ : ℝ => (1 : ℂ)) := by
    funext t
    change (f t : ℂ) * star (f t : ℂ) = 1
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one]
  have product := d.mul d.star
  change HasDerivAt ((fun t => (f t : ℂ)) * (fun t => star (f t : ℂ)))
    (w * star (f 0 : ℂ) + (f 0 : ℂ) * star w) 0 at product
  rw [unit,start,Circle.coe_one,star_one,mul_one,one_mul] at product
  have c : HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 0 := by apply hasDerivAt_const
  have zz : w.re + w.re = 0 := by
    simpa only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.zero_re] using
      congrArg Complex.re (product.unique c)
  rw [← two_mul] at zz
  have r : w.re = 0 := (mul_eq_zero.mp zz).resolve_left two_ne_zero
  have iw := Complex.re_add_im w
  rw [r,Complex.ofReal_zero,zero_add] at iw
  exact ⟨start,by rw [iw]; exact d⟩

theorem Runs.mul {f g : ℝ → Circle} {u v : ℝ} (a : Runs f u) (b : Runs g v) :
    Runs (fun t => f t * g t) (u+v) := by
  have eq : (fun t => ((f t * g t : Circle) : ℂ)) =
      (fun t => (f t : ℂ)) * (fun t => (g t : ℂ)) :=
    funext fun t => Circle.coe_mul (f t) (g t)
  constructor
  · change f 0 * g 0 = 1
    rw [a.1,b.1,one_mul]
  · rw [eq,Complex.ofReal_add,add_mul]
    simpa only [a.1,b.1,Circle.coe_one,mul_one,one_mul] using a.2.mul b.2

theorem Runs.rev {f : ℝ → Circle} {u : ℝ} (a : Runs f u) :
    Runs (fun t => (f t)⁻¹) (-u) := by
  constructor
  · change (f 0)⁻¹ = 1
    rw [a.1,inv_one]
  · simpa only [Complex.star_def,Circle.coe_inv_eq_conj,map_mul,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul] using a.2.star

theorem all_rates (p : ℝ → Four) (u : Angles)
    (four : ∀ b c : Bool, Runs (fun t => (pick (positiveSlot b c)).val (p t))
      (speed u (positiveSlot b c))) (i : Lamps) :
    Runs (fun t => (pick i).val (p t)) (speed u i) := by
  simp only [pick_read, speed_read] at four ⊢
  rcases i with w|⟨⟨b,c⟩,j⟩
  · refine ⟨rfl,?_⟩
    change HasDerivAt (fun _ : ℝ => (↑(1 : Circle) : ℂ))
      (((0 : ℝ) : ℂ) * Complex.I) 0
    rw [Complex.ofReal_zero,zero_mul]
    apply hasDerivAt_const
  · have pos : Runs (fun t => (pick (.inr ((b,false),j))).val (p t))
        (speed u (.inr ((b,false),j))) := by
      simp only [pick_read, speed_read]
      fin_cases j
      · exact four b false
      · exact four b true
      · cases b
        · exact ((four false false).mul (four false true)).rev
        · exact ((four true false).mul (four true true)).rev
    simp only [pick_read, speed_read] at pos
    cases c
    · exact pos
    · exact pos.rev

end BHT4Block.Velocity
