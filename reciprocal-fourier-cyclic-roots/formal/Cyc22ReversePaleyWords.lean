module

public import Cyc22ReversePaleyRetag

/-! The exact signed-word criterion on the two separately retained column layers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Nonzero supported signal annihilating the constant, anchor and specified sign columns. -/
structure SignedWord (q : C22ProjectiveRoot) (k : F) (E D : Keys)
    (w : Signal) : Prop where
  live : w ≠ 0
  support : Within E w
  mass : price w 1 = 0
  hole : price w (anchor q k) = 0
  sign : ∀ t ∈ D, price w (column t) = 0

theorem retag_iff {q : C22ProjectiveRoot} {k : F} {E D : Keys} {w : Signal}
    (hk : k ≠ 0) :
    Weight q k E short D w ↔ SignedWord q k E D (retag q k w) := by
  constructor
  · intro h
    refine ⟨(retag_nonzero q k w).mpr h.live,(retag_support q k w E).mpr h.support,
      (retag_first q k w).trans h.first,(retag_second q k w).trans h.second,?_⟩
    intro t ht
    have hc := retag_column q hk w t
    rw [h.first,h.second,h.residual t ht,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (bias_ne q hk)
  intro h
  have hx := h.mass
  have hy := h.hole
  rw [retag_first] at hx
  rw [retag_second] at hy
  refine ⟨(retag_nonzero q k w).mp h.live,(retag_support q k w E).mp h.support,hx,hy,?_⟩
  intro t ht
  have hc := retag_column q hk w t
  rw [hx,hy,h.sign t ht,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (phase_live q k t)

theorem word_test {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = short) :
    0 < loss q (sites (U,V)) ↔
      ∃ w : Signal, SignedWord q b (keys V u)ᶜ (keys V v) w := by
  have he (S : Keys) : pulled 0 1 S = S := by
    ext x
    simp [pulled]
  rw [quotient_chart (m := 0) hr hc hb one_ne_zero z,hy,he,he,mul_one]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(retag_iff hb).mp h⟩
  rintro ⟨w,h⟩
  obtain ⟨g,rfl⟩ := retag_preimage q b w
  exact ⟨g,(retag_iff hb).mpr h⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
