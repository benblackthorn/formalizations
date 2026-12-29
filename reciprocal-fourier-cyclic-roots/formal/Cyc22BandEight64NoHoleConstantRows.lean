module

public import Cyc22BandEight64NoHoleMonicBlocks
public import Cyc22BandEight64NoHoleFourJets
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Coeff

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

theorem dividedWave_zero {n : ℕ} (x : Fin n → F₁₁) (r : Fin n)
    (hr : r.val < 6) (T : F₁₁) :
    dividedWave x r T 0 = T ^ r.val := by
  have lt : (X^r.val : F₁₁[X]).degree < (nodes x).degree := by
    rw [degree_X_pow,nodes_degree]
    exact WithBot.coe_lt_coe.mpr r.isLt
  have fact : ∀ i : Fin 6, (i.val.factorial : F₁₁) ≠ 0 := by decide
  have hf : (r.val.factorial : F₁₁) ≠ 0 := fact ⟨r.val,hr⟩
  rw [dividedWave,Nat.add_zero,remainder,(modByMonic_eq_self_iff (nodes_monic x)).mpr lt,
    coeff_X_pow_self,one_mul,waveCoeff,mul_comm (T ^ r.val),← mul_assoc,
    mul_inv_cancel₀ hf,one_mul]

variable {x t : Fin 8 → F₁₁} {M : Matrix (Fin 8) (Fin 8) F₁₁[X]}

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
