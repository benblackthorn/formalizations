module

public import Cyc22PaleyBandSevenParityPivot
public import Cyc22PaleyBandSevenParityThird
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

variable {K : Type*} [Field K] [CharP K 2]

/-- Product of the function values at all four entries. -/
@[expose] def fourth (g : F → K) (p : Panel) : K := g p.a * g p.b * g p.c * g p.d

omit [CharP K 2] in
theorem quartic_at (p : Panel) (h : p.total = 0) (w : Wave K) (k : F)
    {x : F} (hx : x ∈ p.points) :
    tone w k x ^ 4 =
    first (tone w k) p * tone w k x ^ 3 - second (tone w k) p * tone w k x ^ 2 +
    first (tone w (-k)) p * tone w k x - fourth (tone w k) p := by
  rw [second_eval,third_eval w k p h,first,fourth]
  rcases (p.mem _).mp hx with rfl|rfl|rfl|rfl <;> ring

omit [CharP K 2] in
theorem next_at (p : Panel) (h : p.total = 0) (w : Wave K) (k : F) (f : F → K)
    (m : ℕ) :
    traceAt p.points (tone w k) f (m+4) =
    first (tone w k) p * traceAt p.points (tone w k) f (m+3) -
    second (tone w k) p * traceAt p.points (tone w k) f (m+2) +
    first (tone w (-k)) p * traceAt p.points (tone w k) f (m+1) -
    fourth (tone w k) p * traceAt p.points (tone w k) f m := by
  simp only [traceAt,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [pow_add,quartic_at p h w k hx]
  ring

/-- Eliminate the missing second or third power using multiplication
by X in the same four-node quotient. No characteristic-zero upper rank
is inferred from a rank drop in characteristic two. -/
structure Stair (α : Type*) [Field α] (m : ℕ → α) (a b c d : α) : Prop where
  recStep : ∀ n : ℕ, m (n+4) = a*m (n+3) - b*m (n+2) + c*m (n+1) - d*m n
  atZero : m 0 = 0
  atOne : m 1 = 0
  free : m 2 = 0 → m 3 = 0 → False

variable {m : ℕ → K} {a b c d : K}

omit [CharP K 2] in
theorem Stair.gap (s : Stair K m a b c d) (u : m 3 = 0) (v : m 4 = 0) :
    b = 0 := by
  have e : m 4 = a*m 3 - b*m 2 + c*m 1 - d*m 0 := s.recStep 0
  have h₂ : m 2 ≠ 0 := fun h => s.free h u
  have he : 0 = -(b*m 2) := by
    simpa only [v,u,s.atZero,s.atOne,mul_zero,sub_zero,add_zero,zero_sub] using e
  exact (mul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_right h₂

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
