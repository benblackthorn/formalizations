module

public import Cyc22PaleyMixedPolynomial

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- A word is an integer sum before collecting equal exponent labels. -/
@[expose] def readAt {R : Type} [AddCommMonoid R] (f : F → R) : List F → R
  | [] => 0
  | x::u => f x + readAt f u

/-- List reading against the nth power function. -/
@[expose] def jet (n : ℕ) (u : List F) : F := readAt (fun t => t^n) u

theorem read_append {R : Type} [AddCommMonoid R] (f : F → R) (u v : List F) :
    readAt f (u ++ v) = readAt f u + readAt f v := by
  induction u with
  | nil => simp [readAt]
  | cons x t ih => simp only [List.cons_append,readAt,ih,add_assoc]

private theorem word_degree (u : List F) : (readAt phasePower u).natDegree ≤ 10 := by
  induction u with
  | nil => simp [readAt]
  | cons x t ih =>
    rw [readAt]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih)
    rw [phasePower,Polynomial.natDegree_X_pow]
    have h := ZMod.val_lt x
    omega

private theorem word_wave (q : C22ProjectiveRoot) (u : List F) :
    atValue (c22ActualCRTPrimeRoot q) (readAt phasePower u) = readAt (capWave q) u := by
  induction u <;> simp_all only [readAt,phasePower,map_add,map_zero,map_pow,atValue_X,capWave]

private theorem word_mass (u : List F) :
    atValue (1 : ℤ) (readAt phasePower u) = (u.length : ℤ) := by
  induction u with
  | nil => simp [readAt]
  | cons x t ih =>
    rw [readAt,map_add,ih]
    simp [phasePower,atValue_X,add_comm]

private theorem word_jet (n : ℕ) (u : List F) :
    momentMap n (readAt phasePower u) = jet n u := by
  unfold jet
  induction u with
  | nil => simp [readAt]
  | cons x t ih => rw [readAt,map_add,ih,phasePower,moment_monomial,readAt]

theorem jet_equal {q : C22ProjectiveRoot} {u v : List F}
    (hc : u.length = v.length) (hw : readAt (capWave q) u = readAt (capWave q) v)
    (n : ℕ) : jet n u = jet n v := by
  have he : readAt phasePower u - readAt phasePower v = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (word_degree u) (word_degree v)))
    · rw [map_sub,word_wave,word_wave,hw,sub_self]
    · rw [map_sub,word_mass,word_mass,hc,sub_self]
  rw [← word_jet,← word_jet,sub_eq_zero.mp he]

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
