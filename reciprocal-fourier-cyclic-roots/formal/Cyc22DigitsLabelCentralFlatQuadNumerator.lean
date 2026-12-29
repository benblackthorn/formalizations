module

public import Cyc22DigitsLabelCentralFlatQuadElementary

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

theorem first_moments (hy : Separated y) :
    let m := measure4 y (instrument y 0)
    m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0 ∧ m 3 = 0 := by
  have h := (instrument_filter hy 0).2
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem second_moments (hy : Separated y) :
    let m := measure4 y (instrument y 1)
    m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2 ∧ m 3 = 0 := by
  have h := (instrument_filter hy 1).2
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem third_moments (hy : Separated y) :
    let m := measure4 y (instrument y 2)
    m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 6 := by
  have h := (instrument_filter hy 2).2
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem fourth_moments (hy : Separated y) :
    measure4 y (instrument y 0) 4 = third4 y ∧
    measure4 y (instrument y 1) 4 = -second4 y * 2 ∧
    measure4 y (instrument y 2) 4 = first4 y * 6 := by
  obtain ⟨a,b,c,d⟩ := first_moments hy
  obtain ⟨e,f,g,h⟩ := second_moments hy
  obtain ⟨k,l,m,n⟩ := third_moments hy
  have hh (i : Fin 3) : measure4 y (instrument y i) 4 =
      first4 y * measure4 y (instrument y i) 3 - second4 y * measure4 y (instrument y i) 2 +
      third4 y * measure4 y (instrument y i) 1 - fourth4 y * measure4 y (instrument y i) 0 :=
    higher _ _ 0
  simp only [hh,a,b,c,d,e,f,g,h,k,l,m,n,mul_zero,mul_one,add_zero,sub_zero,zero_add,zero_sub,
    neg_mul]; simp

theorem centered_moments (hy : Separated y) (hs : first4 y = 0) :
    measure4 y (instrument y 1) 5 = third4 y * 2 ∧
    measure4 y (instrument y 2) 5 = -second4 y * 6 ∧
    measure4 y (instrument y 2) 6 = third4 y * 6 := by
  obtain ⟨_,f,g,h⟩ := second_moments hy
  obtain ⟨_,l,m,n⟩ := third_moments hy
  have hu := (fourth_moments hy).2.2
  have hh (i : Fin 3) : measure4 y (instrument y i) 5 =
      first4 y * measure4 y (instrument y i) 4 - second4 y * measure4 y (instrument y i) 3 +
      third4 y * measure4 y (instrument y i) 2 - fourth4 y * measure4 y (instrument y i) 1 :=
    higher _ _ 1
  have he : measure4 y (instrument y 2) 6 = first4 y * measure4 y (instrument y 2) 5 -
      second4 y * measure4 y (instrument y 2) 4 + third4 y * measure4 y (instrument y 2) 3 -
      fourth4 y * measure4 y (instrument y 2) 2 := higher _ _ 2
  simp only [he,hh,hu,f,g,h,l,m,n,hs,zero_mul,mul_zero,add_zero,sub_zero,zero_add,zero_sub,
    neg_mul]; simp

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
