module

public import Cyc22DigitsLabelCentralFlatQuadSevenPrincipal

import Mathlib.Algebra.BigOperators.NatAntidiagonal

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

/-- Vanishing in all degrees strictly below d. -/
abbrev Order (d : ℕ) (p : Series) := ∀ n, n < d → p.coeff n = 0

variable {p r : Series} {d e : ℕ}

theorem Order.add (h : Order d p) (g : Order d r) : Order d (p+r) := by
  intro n hn
  rw [Polynomial.coeff_add,h n hn,g n hn,zero_add]

theorem Order.sub (h : Order d p) (g : Order d r) : Order d (p-r) := by
  intro n hn
  rw [Polynomial.coeff_sub,h n hn,g n hn,sub_zero]

theorem Order.mul (h : Order d p) (g : Order e r) : Order (d+e) (p*r) := by
  intro n hn
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun i hi' => ?_
  have him := Finset.mem_range.mp hi'
  by_cases hi : i < d
  · rw [h i hi,zero_mul]
  rw [g (n-i) (by omega),mul_zero]

theorem Order.down (h : Order d p) (he : e ≤ d) : Order e p :=
  fun n hn => h n (lt_of_lt_of_le hn he)

theorem Order.weak (p : Series) : Order 0 p := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Order.sum {I : Type} {s : Finset I} {f : I → Series}
    (h : ∀ i ∈ s, Order d (f i)) : Order d (∑ i ∈ s, f i) := by
  intro n hn
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi n hn

/-- Minimum orders four, three, two and two assigned by column. -/
abbrev delay (i : Fin 4) : ℕ := ![4,3,2,2] i

/-- Entrywise order bound prescribed by the column delays. -/
abbrev Delayed (M : Grid Series) := ∀ i j, Order (delay j) (M i j)

variable {M : Grid Series}

theorem Delayed.three (h : Delayed M) (a b c : Fin 4)
    (hd : 7 ≤ delay a + delay b + delay c) :
    Order 7 (Exterior.three M a b c a b c) := by
  have e₁ := (((h a a).mul (h b b)).mul (h c c)).down hd
  have e₂ := (((h a a).mul (h b c)).mul (h c b)).down
    (by omega : 7 ≤ delay a + delay c + delay b)
  have e₃ := (((h a b).mul (h b a)).mul (h c c)).down
    (by omega : 7 ≤ delay b + delay a + delay c)
  have e₄ := (((h a b).mul (h b c)).mul (h c a)).down
    (by omega : 7 ≤ delay b + delay c + delay a)
  have e₅ := (((h a c).mul (h b a)).mul (h c b)).down
    (by omega : 7 ≤ delay c + delay a + delay b)
  have e₆ := (((h a c).mul (h b b)).mul (h c a)).down
    (by omega : 7 ≤ delay c + delay b + delay a)
  exact ((((e₁.sub e₂).sub e₃).add e₄).add e₅).sub e₆

theorem Delayed.all (h : Delayed M) : Order 7 M.det := by
  rw [Matrix.det_apply']
  apply Order.sum
  intro σ _
  rw [Fin.prod_univ_four]
  have hp := (((h (σ 0) 0).mul (h (σ 1) 1)).mul (h (σ 2) 2)).mul (h (σ 3) 3)
  exact ((Order.weak _).mul hp).down (by decide)

theorem Delayed.rest (h : Delayed M) : Order 7 (remainder M) := by
  have p : Order 7 (two M 0 1) :=
    ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  exact ((((p.add (h.three 0 1 2 (by decide))).add (h.three 0 1 3 (by decide))).add
    (h.three 0 2 3 (by decide))).add (h.three 1 2 3 (by decide))).add h.all

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
