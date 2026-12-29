module

public import BHC5CyclotomicSlots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

/-! The same φ(q) rational slots test a rational vector at ξ and a
complex vector at all ξ^u. No action on an unknown complex vector. -/

noncomputable section
open Polynomial
namespace Butson.SheetMeasure.Cyclo

variable {I K : Type} [Fintype I] [Field K]

/-- Combine cyclotomic remainders with the given coefficients after extending scalars. -/
def pack (q : ℕ) (σ : ℚ →+* K) (e : I → ℕ) (x : I → K) : K[X] :=
  ∑ j, C (x j) * (piece q (e j)).map σ

theorem packed_coeff (q : ℕ) (σ : ℚ →+* K) (e : I → ℕ) (x : I → K) (n : ℕ) :
    (pack q σ e x).coeff n = ∑ j, σ ((piece q (e j)).coeff n) * x j := by
  rw [pack, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_C_mul, coeff_map, mul_comm]

theorem packed_degree (q : ℕ) (σ : ℚ →+* K) (e : I → ℕ) (x : I → K) :
    (pack q σ e x).degree < (Nat.totient q : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [packed_coeff]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [(degree_lt_iff_coeff_zero _ _).mp (piece_degree q (e j)) n hn,
    _root_.map_zero, zero_mul]

theorem packed_zero (q : ℕ) (σ : ℚ →+* K) (e : I → ℕ) (x : I → K) :
    pack q σ e x = 0 ↔ ∀ n : Fin (Nat.totient q),
      (∑ j, σ ((piece q (e j)).coeff n.val) * x j) = 0 := by
  constructor
  · intro h n
    rw [← packed_coeff, h, coeff_zero]
  · intro h
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro n
    rw [coeff_zero]
    by_cases hn : n < Nat.totient q
    · rw [packed_coeff]
      exact h ⟨n, hn⟩
    · exact (degree_lt_iff_coeff_zero _ _).mp (packed_degree q σ e x) n (le_of_not_gt hn)

/-- Canonical embedding of rational coefficients into the complex numbers. -/
abbrev intoC : ℚ →+* ℂ := algebraMap ℚ ℂ

theorem packed_cast (q : ℕ) (e : I → ℕ) (x : I → ℚ) :
    (pack q (RingHom.id ℚ) e x).map intoC = pack q intoC e (fun j => intoC (x j)) := by
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro n
  rw [coeff_map, packed_coeff, packed_coeff, _root_.map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact _root_.map_mul intoC _ _

variable {q : ℕ} [NeZero q] {ξ : ℂ}

theorem packed_eval (hz : IsPrimitiveRoot ξ q) (e : I → ℕ) (y : I → ℂ) :
    (pack q intoC e y).eval ξ = ∑ j, ξ ^ (e j) * y j := by
  rw [pack, eval_finsetSum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_mul, eval_C, show ((piece q (e j)).map intoC).eval ξ = _ from
    piece_eval hz (e j), mul_comm]

theorem rational_slots (hz : IsPrimitiveRoot ξ q) (e : I → ℕ) (x : I → ℚ) :
    (∑ j, ξ ^ (e j) * intoC (x j)) = 0 ↔
      ∀ n : Fin (Nat.totient q), (∑ j, (piece q (e j)).coeff n.val * x j) = 0 := by
  change _ ↔ ∀ n : Fin (Nat.totient q),
    (∑ j, (RingHom.id ℚ) ((piece q (e j)).coeff n.val) * x j) = 0
  rw [← packed_zero q (RingHom.id ℚ) e x, ← packed_eval hz e (fun j => intoC (x j)), ← packed_cast]
  constructor
  · exact rat_zero hz (packed_degree q _ e x)
  · intro h
    rw [h, Polynomial.map_zero, eval_zero]

theorem complex_slots (hz : IsPrimitiveRoot ξ q) (e : I → ℕ) (y : I → ℂ) :
    (∀ u : (ZMod q)ˣ, (∑ j, conjugate ξ u ^ (e j) * y j) = 0) ↔
      ∀ n : Fin (Nat.totient q), (∑ j, intoC ((piece q (e j)).coeff n.val) * y j) = 0 := by
  rw [← packed_zero q intoC e y]
  constructor
  · intro h
    apply complex_zero hz (packed_degree q _ e y)
    intro u
    rw [packed_eval (primitive hz u), h u]
  · intro h u
    rw [← packed_eval (primitive hz u) e y, h, eval_zero]

end Butson.SheetMeasure.Cyclo
end
