module

public import Cyc22PaleyBandSevenParityProbe

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- If all pair labels occurred with even multiplicity then both the
first pair and the first/third pair would have to repeat across the
opposite edge. This would identify two different indices. -/
theorem two_opposite (p : Panel) (h : ∀ z, second (deltaAt K z) p = 0) : False := by
  have u : p.c + p.d = p.a + p.b := by
    by_contra h₁
    have s := h (p.a+p.b)
    have h₂ : p.b + p.c ≠ p.a + p.b := by
      rw [add_comm p.b p.c]
      exact fun e => p.ac (add_right_cancel e.symm)
    have h₃ : p.b + p.d ≠ p.a + p.b := by
      rw [add_comm p.b p.d]
      exact fun e => p.ad (add_right_cancel e.symm)
    simp [second,deltaAt,h₁,h₂,h₃,Ne.symm p.bc,Ne.symm p.bd] at s
  have v : p.b + p.d = p.a + p.c := by
    by_contra h₁
    have s := h (p.a+p.c)
    have h₂ : p.c + p.d ≠ p.a + p.c := by
      rw [add_comm p.c p.d]
      exact fun e => p.ad (add_right_cancel e.symm)
    simp [second,deltaAt,h₁,h₂,p.bc,Ne.symm p.cd,Ne.symm p.ab] at s
  have h₂ : (2 : F) * p.b + (p.a-p.d) = 2 * p.c + (p.a-p.d) := by
    calc
      _ = (p.a+p.b) + (p.b-p.d) := by ring
      _ = (p.c+p.d) + (p.b-p.d) := by rw [u]
      _ = (p.b+p.d) + (p.c-p.d) := by ring
      _ = (p.a+p.c) + (p.c-p.d) := by rw [v]
      _ = _ := by ring
  exact p.bc (mul_left_cancel₀ (by decide : (2 : F) ≠ 0) (add_right_cancel h₂))

theorem second_survives (w : Wave K) (p : Panel)
    (h : ∀ k, k ≠ 0 → second (tone w k) p = 0) : False := by
  apply two_opposite (K := K) p
  intro z
  rw [← second_probe w]
  exact Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = 0
    · rw [hk,second_zero,zero_mul]
    · rw [h k hk,zero_mul]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
