module

public import Cyc22IntegralPivot

/-! Cramer coefficients on the chosen pivot. Nothing is inverted in a truncated ring. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {I S : Type} [Fintype I] [DecidableEq I]

/-- Integer polynomial table of indexed body entries with a distinguished high column. -/
structure Table (I S : Type) where
  /-- Integer polynomial entries indexed by site and body column. -/
  body : S → I → ℤ[X]
  /-- Distinguished polynomial entry at each site. -/
  high : S → ℤ[X]

namespace Table

/-- Square body submatrix selected by a site enumeration. -/
@[expose] noncomputable def square (T : Table I S) (e : I → S) : Matrix I I ℤ[X] :=
  Matrix.of fun i j => T.body (e i) j

/-- Negated adjugate action on the high column of the selected submatrix. -/
@[expose] noncomputable def signed (T : Table I S) (e : I → S) (i : I) : ℤ[X] :=
  -∑ j, (T.square e).adjugate i j * T.high (e j)

/-- Determinant-scaled high entry plus the body action on the signed solution. -/
@[expose] noncomputable def residual (T : Table I S) (e : I → S) (s : S) : ℤ[X] :=
  (T.square e).det * T.high s + ∑ i, T.body s i * T.signed e i

/-- Trivial kernel of the selected square body evaluated at zero. -/
@[expose] def solitary (T : Table I S) (e : I → S) : Prop :=
  kernelFree ((atInt (0 : F)).mapMatrix (T.square e))

/-- Nontrivial complex linear relation involving the body columns and high column. -/
@[expose] def dependent (T : Table I S) (q : C22ProjectiveRoot) : Prop :=
  ∃ (x : I → ℂ) (a : ℂ), (a ≠ 0 ∨ ∃ i, x i ≠ 0) ∧
    ∀ s, (∑ i, atInt (capWave q 1 - 1) (T.body s i) * x i) +
      atInt (capWave q 1 - 1) (T.high s) * a = 0

theorem row_cramer {T : Table I S} {x : I → ℂ} {a : ℂ}
    (f : ℤ[X] →+* ℂ) (e : I → S)
    (he : ∀ s, (∑ i, f (T.body s i) * x i) + f (T.high s) * a = 0) (i : I) :
    f (T.signed e i) * a = f (T.square e).det * x i := by
  rw [← adj_apply (T.square e) f x i, signed, map_neg, map_sum, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change -(f ((T.square e).adjugate i j * T.high (e j)) * a) =
    f ((T.square e).adjugate i j) * ∑ k, f (T.body (e j) k) * x k
  rw [eq_neg_of_add_eq_zero_left (he (e j)), map_mul]
  ring

theorem clean {T : Table I S} {e : I → S} {q : C22ProjectiveRoot}
    (hp : T.solitary e) (hd : T.dependent q) (s : S) :
    atInt (capWave q 1 - 1) (T.residual e s) = 0 := by
  obtain ⟨x, a, hn, he⟩ := hd
  let f := atInt (capWave q 1 - 1)
  have hu : f (T.square e).det ≠ 0 := live_lift q (T.square e) hp
  have hc := row_cramer (T := T) f e he
  have ha : a ≠ 0 := by
    rcases hn with h | ⟨i, hi⟩
    · exact h
    intro hz
    have h := hc i
    rw [hz, mul_zero] at h
    exact mul_ne_zero hu hi h.symm
  change f (T.residual e s) = 0
  apply mul_right_cancel₀ ha
  rw [residual, map_add, map_mul, map_sum, add_mul, Finset.sum_mul, zero_mul]
  calc
    _ = f (T.square e).det * (f (T.high s) * a) +
        ∑ i, f (T.body s i) * (f (T.square e).det * x i) := by
      simp only [map_mul, mul_assoc, hc]
    _ = f (T.square e).det *
        ((∑ i, f (T.body s i) * x i) + f (T.high s) * a) := by
      rw [mul_add, Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = 0 := by rw [he s, mul_zero]

end Table

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
