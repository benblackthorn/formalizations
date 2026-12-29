module

public import Cyc22DigitsLabelCentralFlatQuadCoefficients
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Marked grid at opposite unit endpoints with the quartet instruments. -/
abbrev block (N : Keys) (y t : Quartet) :=
  markedGrid (-1) 1 N y t (instrument t) (instrument y)

/-- Signed mixed moment of the two displacements from the unit endpoints. -/
abbrev wedge (N : Keys) (i j : ℕ) :=
  ∑ s : F, fieldInk N s * (1-s)^i * (s+1)^j

/-- Matrix formed by taking the same jet coefficient in each cell. -/
abbrev atJet (M : Grid3 CoeffRow) (n : ℕ) : Grid3 F := fun i j => jet (M i j) n

theorem element_jet (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) (i j : Fin 3) (hn : n ≤ 3) :
    jet (block N y t i j) n =
      ∑ k ∈ Finset.range (n+1), coeff4 t i k * coeff4 y j (n-k) *
        wedge N (col i+k) (col j+(n-k)) := by
  simp only [block,markedGrid,signedCell,jet_sum,jet_scale,
    jet_prod _ _ (show n ≤ 10 by omega),Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [focus_jet q (col_limit i) (instrument_filter ht i) _ (show k ≤ 3 by omega),
    focus_jet q (col_limit j) (instrument_filter hy j) _ (show n-k ≤ 3 by omega),
    sub_neg_eq_add]
  unfold coeff4 fieldInk
  ring

/-- Initial three-by-three matrix of signed mixed moments. -/
abbrev initial (N : Keys) : Grid3 F := fun i j => wedge N (col i) (col j)
/-- Row perturbation with the first wedge exponent shifted. -/
abbrev alongT (N : Keys) (k : ℕ) (v : TripleJets.Labels) : Grid3 F :=
  fun i j => v i * wedge N (col i+k) (col j)
/-- Column perturbation with the second wedge exponent shifted. -/
abbrev alongY (N : Keys) (k : ℕ) (v : TripleJets.Labels) : Grid3 F :=
  fun i j => v j * wedge N (col i) (col j+k)

theorem entry_zero (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) : atJet (block N y t) 0 = initial N := by
  funext i j
  rw [atJet,element_jet q hy ht N i j (by decide : 0 ≤ 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    coeff_start hy,coeff_start ht,Nat.add_zero,one_mul,initial]

theorem entry_one (q : C22ProjectiveRoot) (hy : Separated y) (ht : Separated t)
    (N : Keys) :
    atJet (block N y t) 1 = alongT N 1 (tilt1 t) + alongY N 1 (tilt1 y) := by
  funext i j
  rw [atJet,element_jet q hy ht N i j (by decide : 1 ≤ 3)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    coeff_start hy,coeff_start ht,Nat.add_zero,one_mul,mul_one,first_coeff hy,first_coeff ht,
    alongT,alongY,Pi.add_apply]
  exact add_comm _ _

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
