module

public import Cyc22IntegralBundles
public import Cyc22IntegralPhysical

/-! All eight equations use the same seventh coefficient, not eight separately chosen lifts. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial AdjFold.EvenCenter

variable {U V : Keys} {Q : Quad}

theorem same_gauge (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (s : Side) (d : F[X]) (w : Fin 6 → F[X]) :
    bundle u (largeWeights u d w) (Q.site s) +
      C (sign s : F) * bundle v (smallWeights v w) (Q.site s) =
      unitFactor ^ 5 * (d * atInt parameter ((ordered u v Q).high s) +
        ∑ i, atInt parameter ((ordered u v Q).body s i) * w i) := by
  rw [large_sum u hu, small_sum v hv, six_sum]
  let z := Q.site s
  let f := atInt parameter
  change _ = unitFactor ^ 5 * (d * f (row u 5 z) +
    (f (row u 1 z) * w 0 + (f (row u 2 z) * w 1 + (f (row u 3 z) * w 2 +
    (f (row u 4 z) * w 3 + (f (C (sign s) * row v 1 z) * w 4 +
    f (C (sign s) * row v 2 z) * w 5))))))
  dsimp only [f, z]
  simp only [map_mul, atInt_C, map_intCast]
  ring

theorem from_lift (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (h : AllRows (ordered u v Q)) :
    ∃ a b, RankSeries u v Q a b := by
  obtain ⟨d, w, hd, hw⟩ := h parameter parameter_divisible
  refine ⟨largeWeights u d w, smallWeights v w, rfl, rfl, ?_, ?_⟩
  · exact adjust_unit u (by decide : 5 < 11) hd
  · intro s
    rw [same_gauge u v hu hv s d w]
    exact dvd_mul_of_dvd_right (hw s) _

theorem physical_series (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (U V : Keys) (Q : Quad) (d : F) (u : IntegralDual U) (v : IntegralDual V)
      (a b : Weights), Layout p U V Q d ∧ RankSeries u v Q a b := by
  obtain ⟨U, V, Q, d, u, v, l, h⟩ := physical_lift q hp
  obtain ⟨a, b, e⟩ := from_lift u v l.large l.small h
  exact ⟨U, V, Q, d, u, v, a, b, l, e⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
