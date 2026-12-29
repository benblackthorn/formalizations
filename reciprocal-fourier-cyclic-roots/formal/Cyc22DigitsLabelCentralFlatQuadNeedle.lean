module

public import Cyc22DigitsLabelCentralFlatQuadCycle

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

/-- The evaluation order is fixed: m is on the first multiplier,
l on the second. The actual omitted frequency has difference δ. -/
abbrev runPair (q : C22ProjectiveRoot) (t : Quartet) (l m : Four ℤ) (δ : F)
    (α β : ℂ) := α*evaluate4 q t m δ - β*evaluate4 q t l δ

theorem run_int (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) (i j : ℤ) :
    runPair q t l m δ i j = 0 ↔ i = 0 ∧ j = 0 := by
  rw [runPair,split_price ht hd hg (constant_steady q i) (constant_steady q j),
    Int.cast_eq_zero,Int.cast_eq_zero]

theorem cross_slot (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) (i j : ℤ) :
    evaluate4 q t m δ * i - evaluate4 q t l δ * j = 0 ↔ i = 0 ∧ j = 0 := by
  rw [mul_comm _ (i : ℂ),mul_comm _ (j : ℂ)]
  exact run_int ht hd hg i j

theorem cross_used (ht : Separated t) (hd : δ ≠ 0)
    (hg : contrast q t l m (-δ) δ ≠ 0) :
    weight4 (crossWord q t l m δ) = used4 l m := by
  classical
  have hh : activeSlots (crossWord q t l m δ).2 = levels4 l m := by
    ext i
    rw [slot_mem,levels4,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    exact not_congr (cross_slot ht hd hg _ _)
  rw [weight4,hh,used4]
  simp only [cross_slot ht hd hg]

theorem cross_sum (q : C22ProjectiveRoot) (t : Quartet)
    (l m : Four ℤ) (δ : F) :
    total4 (crossWord q t l m δ) = runPair q t l m δ (mass4 l) (mass4 m) := by
  simp only [total4,ones,act,mass4,zOnes,runPair,
    Int.cast_add,Int.cast_mul,Int.cast_one]
  ring

theorem cross_row (q : C22ProjectiveRoot) (r a : F) (t : Quartet)
    (l m : Four ℤ) (δ x : F) :
    row4 (shift4 r a t) (crossWord q (shift4 r a t) l m δ) (changeKey r a x) =
      sign a * runPair q (shift4 r a t) l m δ (signedAt t l x) (signedAt t m x) := by
  simp only [row4,shift4,point,changeThree,act,runPair,signedAt,Int.cast_add,
    Int.cast_mul,intTone_cast,sign_shift]
  ring

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
