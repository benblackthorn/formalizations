module

public import Cyc22ReverseOverlapSlots

/-! Append the true difference of two short equations as the last row on the same frequencies. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- Coefficient of the last row. Over the integers this retains the diagonal 11 term. -/
@[expose] def lastEntry {L : Type} [CommRing L] (w : F → L) (Y : Keys) (t u e : F) : L :=
  2 * (∑ x ∈ Y, w (-(x * e)) * (w (x * t) - w (x * u))) -
    11 * ((if e = t then (1 : L) else 0) - (if e = u then (1 : L) else 0))

/-- Three actual zero rows, then one signed equation. The row and column orders are retained. -/
@[expose] def block {L : Type} [CommRing L] (w : F → L) (H : Fin 3 → F) (E : Fin 4 → F)
    (Y : Keys) (t u : F) : Matrix (Fin 4) (Fin 4) L := Matrix.of fun i j =>
  if hi : i.val < 3 then w (-(H ⟨i.val, hi⟩ * E j)) else lastEntry w Y t u (E j)

variable {q : C22ProjectiveRoot} {R S C D : Keys} {P a : Signal} {b : ℂ}

theorem Border.synthesis (z : Border q R S C D P a b) (Y : Keys) (v : F → ℂ) :
    (∑ e ∈ Cᶜ, (∑ x ∈ Y, phase q (-(x * e)) * v x) * a e) =
      ∑ x ∈ Y, P x * v x := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [z.inverse x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem Border.last (z : Border q R S C D P a b) {t u : F} (ht : t ∈ D) (hu : u ∈ D) :
    (∑ e ∈ Cᶜ, lastEntry (phase q) (S.erase 0) t u e * a e) = 0 := by
  have g := z.synthesis (S.erase 0) (fun x => phase q (x * t) - phase q (x * u))
  simp only [lastEntry, sub_mul, mul_assoc (2 : ℂ), mul_assoc (11 : ℂ),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [g, z.diagonal t, z.diagonal u, z.difference ht hu, sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
