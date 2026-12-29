module

public import Cyc22DigitsLabelCentralFlatQuadSevenSecondMinors

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- A term disappears if either column has not started, or if
their two powers coincide (a rank-one contribution). -/
theorem stationary (A B : Triple) (i j : Fin 4) (k l : ℕ)
    (h : k < delay i ∨ l < delay j ∨ i.val+k = j.val+l) :
    term A B i j k l = 0 := by
  unfold term
  rcases h with h | h | h
  · rw [early_zero A B i i _ h,early_zero A B j i _ h,zero_mul,zero_mul,sub_zero]
  · rw [early_zero A B j j _ h,early_zero A B i j _ h,mul_zero,mul_zero,sub_zero]
  by_cases hk : k = 0
  · simp [entry,hk]
  by_cases hl : l = 0
  · simp [entry,hl]
  simp only [entry,ite_eq_right hk,ite_eq_right hl,element,h]
  ring

/-- Product of two reduced entries with a ratio factor through order six. -/
abbrev cell (A B : Triple) (i j : Fin 4) (n : ℕ) : F :=
  if h : 0 < n ∧ n ≤ 6 then
    ratios j ⟨n,by omega⟩ * residue A (j.val+n) j * residue B (j.val+n) i
  else 0

theorem entry_read (A B : Triple) (i j : Fin 4) (n : ℕ) (hn : n ≤ 6) :
    entry A B i j n = cell A B i j n := by
  by_cases h : n = 0
  · simp [entry,cell,h]
  rw [entry,ite_eq_right h,element,cell,dite_eq_left (by omega : 0 < n ∧ n ≤ 6)]
  exact congrArg (fun c => c * residue A (j.val+n) j * residue B (j.val+n) i)
    (ratios_read j ⟨n,by omega⟩)

/-- Moment triple obtained by doubling and tripling the first two parameters. -/
abbrev pack (a b c : F) : Triple := ⟨2*a,3*b,c⟩

theorem pack_eq (A : Triple) : pack (alpha A) (beta A) A.e = A := by
  have h₂ : (2:F) ≠ 0 := by decide
  have h₃ : (3:F) ≠ 0 := by decide
  unfold alpha beta pack
  rw [mul_comm (2:F),mul_comm (3:F),div_mul_cancel₀ _ h₂,div_mul_cancel₀ _ h₃]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
