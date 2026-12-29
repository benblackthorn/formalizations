module

public import Cyc22DigitsLabelCentralFlatQuadSevenMoments

import Mathlib.Data.Finset.BooleanAlgebra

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

namespace Low

variable {D J : Keys}

/-- Twice the leading remainder coefficient, expressed on the two
original five-sets. Neither argument may be silently complemented. -/
@[expose] def head (D J : Keys) : F :=
  (total D + total J)^2 + second D + second J

/-- Full-field functional. Repeated roots across factors are retained. -/
@[expose] def joint (D J : Keys) : F :=
  ∑ x : F, roots Dᶜ x * roots Jᶜ x

theorem total_compl (X : Keys) : total Xᶜ = -total X := by
  have hs : total X + total Xᶜ = 0 := by
    unfold total
    rw [← Finset.sum_union disjoint_compl_right,Finset.union_compl]
    exact total_univ
  calc
    total Xᶜ = (total X + total Xᶜ) - total X := by ring
    _ = -total X := by rw [hs, zero_sub]

theorem second_compl (X : Keys) : second Xᶜ = -second X := by
  have hs : second X + second Xᶜ = 0 := by
    unfold second
    rw [← Finset.sum_union disjoint_compl_right,Finset.union_compl]
    exact second_univ
  calc
    second Xᶜ = (second X + second Xᶜ) - second X := by ring
    _ = -second X := by rw [hs, zero_sub]

theorem two_joint (hd : D.card = 5) (hj : J.card = 5) :
    2*joint D J = -head D J := by
  have hd' : Dᶜ.card = 6 := by
    rw [Finset.card_compl,ZMod.card,hd]
  have hj' : Jᶜ.card = 6 := by
    rw [Finset.card_compl,ZMod.card,hj]
  have hl := ((unit_trace.group Jᶜ).group Dᶜ).last 0 (by omega)
  simp only [pow_zero,mul_one,one_mul,total_compl,second_compl,add_zero] at hl
  unfold joint head
  rw [hl]
  ring

theorem joint_zero_iff (hd : D.card = 5) (hj : J.card = 5) :
    joint D J = 0 ↔ head D J = 0 := by
  have h := two_joint hd hj
  constructor
  · intro hz
    rw [hz,mul_zero] at h
    exact neg_eq_zero.mp h.symm
  · intro hz
    rw [hz,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)

/-- Exchange one member of the specified channel only. -/
@[expose] def exchange (X : Keys) (old new : F) : Keys :=
  insert new (X.erase old)

theorem exchange_sums {X : Keys} {h j : F} (hh : h ∈ X) (hj : j ∉ X) :
    total (exchange X h j) = j + (total X - h) ∧
    second (exchange X h j) = j^2 + (second X - h^2) := by
  have hm : j ∉ X.erase h := fun e => hj (Finset.mem_of_mem_erase e)
  unfold total second exchange
  rw [Finset.sum_insert hm,Finset.sum_insert hm,
    ← Finset.add_sum_erase _ (fun x : F => x) hh,
    ← Finset.add_sum_erase _ (fun x : F => x^2) hh]
  constructor <;> ring

/-- A positive extra at h moves the omitted set D from h to j. -/
theorem head_positive {h j : F} (hh : h ∈ D) (hj : j ∉ D) (J : Keys) :
    head (exchange D h j) J - head D J =
      2*(j-h)*(total D+total J+j) := by
  unfold head
  rw [(exchange_sums hh hj).1,(exchange_sums hh hj).2]
  ring

/-- A negative extra at h moves the selected set J from j to h. -/
theorem head_negative {h j : F} (D : Keys) (hj : j ∈ J) (hh : h ∉ J) :
    head D (exchange J j h) - head D J =
      2*(h-j)*(total D+total J+h) := by
  unfold head
  rw [(exchange_sums hj hh).1,(exchange_sums hj hh).2]
  ring

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
