module

public import Cyc22ReverseSynthesis
public import Cyc22ReverseChart

/-! Equivalence for the actual ordered U,V; no rank converse for a leading fault. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TwoDouble.Seed

attribute [local instance] primeFact

theorem quotient_iff {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b m n : F} {M Y C D : Keys}
    (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0) (hn : n ≠ 0)
    (hm : copy a b M = keys U s) (hy : copy a b Y = keys U t)
    (hC : copy m n C = keys V u) (hD : copy m n D = keys V v) (z : Layout M Y) :
    0 < loss q (sites (U,V)) ↔
      ∃ w : Signal, Weight q (b*n) Cᶜ Y D w := by
  rw [physical_order hr hc,← hm,← hy,← hC,← hD,normalize hb]
  exact ⟨weighted z (mul_ne_zero hb hn),fun ⟨_,h⟩ => synthesize z (mul_ne_zero hb hn) h⟩

theorem quotient_chart {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b m n : F}
    (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0) (hn : n ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t))) :
    0 < loss q (sites (U,V)) ↔
      ∃ w : Signal, Weight q (b*n) (pulled m n (keys V u))ᶜ (pulled a b (keys U t))
        (pulled m n (keys V v)) w :=
  quotient_iff hr hc hb hn (restore a _ hb) (restore a _ hb)
    (restore m _ hn) (restore m _ hn) z

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
