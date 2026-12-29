module

public import Cyc22IntegralNormal

/-! Bilateral relation in one common polynomial gauge, at the actual ordered frequencies. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

/-- Polynomial weights indexed by nonnegative row orders. -/
abbrev Weights := ℕ → F[X]

variable {U V : Keys}

/-- Sum of normalized dual rows multiplied by their polynomial weights. -/
@[expose] noncomputable def bundle (u : IntegralDual U) (a : Weights) (z : F) : F[X] :=
  ∑ r ∈ Finset.range U.card, normalRow u r z * a r

/-- Initial weight constraints with signed divisibility by the tenth power. -/
structure RankSeries (u : IntegralDual U) (v : IntegralDual V) (Q : Quad)
    (a b : Weights) : Prop where
  first : a 0 = 0
  second : b 0 = 0
  unit : (a 5).coeff 0 ≠ 0
  signed : ∀ s, X ^ 10 ∣
    bundle u a (Q.site s) + C (sign s : F) * bundle v b (Q.site s)

/-- Polynomial weights for the larger dual block from the six unknowns. -/
@[expose] noncomputable def largeWeights (u : IntegralDual U) (d : F[X])
    (w : Fin 6 → F[X]) : Weights
  | 1 => adjust u 1 5 (w 0)
  | 2 => adjust u 2 5 (w 1)
  | 3 => adjust u 3 5 (w 2)
  | 4 => adjust u 4 5 (w 3)
  | 5 => adjust u 5 5 d
  | _ => 0

/-- Polynomial weights for the smaller dual block from the six unknowns. -/
@[expose] noncomputable def smallWeights (v : IntegralDual V) (w : Fin 6 → F[X]) : Weights
  | 1 => adjust v 1 5 (w 4)
  | 2 => adjust v 2 5 (w 5)
  | _ => 0

theorem large_sum (u : IntegralDual U) (hu : U.card = 6) (d : F[X])
    (w : Fin 6 → F[X]) (z : F) :
    bundle u (largeWeights u d w) z = unitFactor ^ 5 *
      (atInt parameter (row u 1 z) * w 0 + atInt parameter (row u 2 z) * w 1 +
       atInt parameter (row u 3 z) * w 2 + atInt parameter (row u 4 z) * w 3 +
       atInt parameter (row u 5 z) * d) := by
  rw [bundle, hu, Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4,
    Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1,
    Finset.sum_range_one]
  simp only [largeWeights, mul_zero, zero_add]
  rw [adjust_row u (by decide : 1 < 11) (by decide : 1 ≤ 5),
    adjust_row u (by decide : 2 < 11) (by decide : 2 ≤ 5),
    adjust_row u (by decide : 3 < 11) (by decide : 3 ≤ 5),
    adjust_row u (by decide : 4 < 11) (by decide : 4 ≤ 5),
    adjust_row u (by decide : 5 < 11) (by decide : 5 ≤ 5)]
  ring

theorem small_sum (v : IntegralDual V) (hv : V.card = 3) (w : Fin 6 → F[X]) (z : F) :
    bundle v (smallWeights v w) z = unitFactor ^ 5 *
      (atInt parameter (row v 1 z) * w 4 + atInt parameter (row v 2 z) * w 5) := by
  rw [bundle, hv, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  simp only [smallWeights, mul_zero, zero_add]
  rw [adjust_row v (by decide : 1 < 11) (by decide : 1 ≤ 5),
    adjust_row v (by decide : 2 < 11) (by decide : 2 ≤ 5)]
  ring

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
