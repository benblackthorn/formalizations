module

public import Cyc22TwelveSingleSevenMoment

/-! The value at the unique missing column is free. The four vanishing coefficients determine it. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Fourier interpolation off zero by a signed two-term expression with prescribed zeros. -/
@[expose] def Interpolates (q : C22ProjectiveRoot) (C : Finset K)
    (s : K → ℂ) : Prop :=
  ∃ (f : K → ℂ) (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧ (∀ x ∈ C, f x = 0) ∧
    ∀ v : K, v ≠ 0 → signal q f v = s v * (a + b * phase q v)

theorem interpolate_iff (q : C22ProjectiveRoot) (C : Finset K) (s : K → ℂ) :
    Interpolates q C s ↔ Four q C s := by
  constructor
  · rintro ⟨f, a, b, hab, hz, hf⟩
    refine ⟨a, b, -signal q f 0, hab, ?_⟩
    intro x hx
    have h := missing_value (q := q) (g := signal q f) (s := s)
      (a := a) (b := b) hf x
    rw [inverse_left, hz x hx, mul_zero] at h
    linear_combination -h
  · rintro ⟨a, b, D, hab, hD⟩
    let g : K → ℂ := fun v => if v = 0 then -D else s v * (a + b * phase q v)
    have hg : ∀ v : K, v ≠ 0 → g v = s v * (a + b * phase q v) := by
      intro v hv
      exact ite_eq_right hv
    refine ⟨invert q g, a, b, hab, ?_, ?_⟩
    · intro x hx
      have h := inverse_left q (invert q g) x
      rw [reconstruct, missing_value (q := q) (g := g) (s := s) (a := a)
        (b := b) hg, hD x hx, show g 0 = -D by exact ite_eq_left rfl, neg_add_cancel] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
    · rw [reconstruct]
      exact hg

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
