module

public import BHT4LaurentAlgebra
public import Mathlib.Analysis.Complex.Basic

public section

/- Any finite Fourier polynomial is a constant plus a single continuous
   coboundary. Only nonresonance at the given p enters the division. -/
namespace BHT4Block.Density

open BHP3CRT.Cubic.Quintic.Phases

/-- Only the zero integer frequency has character value one at the chosen point. -/
@[expose] def Nonresonant (p : Four) : Prop :=
  ∀ a b c d : ℤ, character p a b c d = 1 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

private theorem split_wave {p : Four} (free : Nonresonant p)
    (z : ℂ) (a b c d : ℤ) :
    ∃ (s : ℂ) (G : Four → ℂ), Continuous G ∧
      ∀ t, z * mode a b c d t = s + (G (p*t) - G t) := by
  by_cases res : mode a b c d p = 1
  · have e : character p a b c d = 1 :=
      Circle.coe_injective (res.trans Circle.coe_one.symm)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := free a b c d e
    refine ⟨z, fun _ => 0, continuous_const, ?_⟩
    intro t
    rw [mode_zero, mul_one, sub_self, add_zero]
  · let k := z / (mode a b c d p - 1)
    have km : k * (mode a b c d p - 1) = z :=
      div_mul_cancel₀ z (sub_ne_zero.mpr res)
    have con : Continuous (fun _ : Four => k) := continuous_const
    refine ⟨0, fun t => k * mode a b c d t, con.mul (continuous_mode a b c d), ?_⟩
    intro t
    simp only [mode_product, zero_add]
    calc
      _ = k * (mode a b c d p - 1) * mode a b c d t := by rw [km]
      _ = _ := by ring

theorem Laurent.split {p : Four} (free : Nonresonant p)
    {f : Four → ℂ} (hf : Laurent f) :
    ∃ (s : ℂ) (G : Four → ℂ), Continuous G ∧
      ∀ t, f t = s + (G (p*t) - G t) := by
  induction hf with
  | wave z a b c d => exact split_wave free z a b c d
  | add _ _ i j =>
    obtain ⟨u,g,hg,eg⟩ := i
    obtain ⟨v,h,hh,eh⟩ := j
    refine ⟨u+v, fun t => g t + h t, hg.add hh, ?_⟩
    intro t
    simp only [eg t, eh t]
    ring

theorem real_split {p : Four} (free : Nonresonant p)
    {f : Four → ℝ} (hf : Laurent (fun t => (f t : ℂ))) :
    ∃ (s : ℝ) (G : Four → ℝ), Continuous G ∧
      ∀ t, f t = s + (G (p*t) - G t) := by
  obtain ⟨z,g,hg,eq⟩ := Laurent.split free hf
  refine ⟨z.re,fun t => (g t).re,Complex.continuous_re.comp hg,?_⟩
  intro t
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] using
    congrArg Complex.re (eq t)

end BHT4Block.Density
