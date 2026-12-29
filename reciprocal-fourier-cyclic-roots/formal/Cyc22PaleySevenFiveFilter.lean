module

public import Cyc22PaleySevenFiveTransport

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- The six coefficients are ordered by *co-degree*. Signs are
applied by the reader; all coefficients are doubled to keep the
two-term symmetric function integral. -/
structure FiveFilter (K : Type) where
  /-- Coefficient at index 0 of the alternating fifth-order recurrence. -/
  n0 : K
  /-- Coefficient at index 1 of the alternating fifth-order recurrence. -/
  n1 : K
  /-- Coefficient at index 2 of the alternating fifth-order recurrence. -/
  n2 : K
  /-- Coefficient at index 3 of the alternating fifth-order recurrence. -/
  n3 : K
  /-- Coefficient at index 4 of the alternating fifth-order recurrence. -/
  n4 : K
  /-- Coefficient at index 5 of the alternating fifth-order recurrence. -/
  n5 : K

variable {K : Type}

/-- Six filter coefficients from the two trace pairs and common scale data. -/
abbrev weave [Mul K] [Sub K] (k a b c d e : K) : FiveFilter K :=
  ⟨k,k*a,a*a-c,e*(b*b-d),k*e*b,k*e⟩

/-- Alternating recurrence using six consecutive values and the filter coefficients. -/
abbrev recur5 [Mul K] [Add K] [Sub K] (p : FiveFilter K) (u v w x y z : K) : K :=
  p.n0*z - p.n1*y + p.n2*x - p.n3*w + p.n4*v - p.n5*u

/-- Sum of the scaled character over the chosen residue set. -/
abbrev traceAt (q : C22ProjectiveRoot) (g : F) (R : Keys) (j : F) :=
  ∑ x ∈ R, chi q g (j*x)

/-- Complex filter assembled from character traces. -/
abbrev board (q : C22ProjectiveRoot) (g : F) (R : Keys) :=
  weave (2:ℂ) (traceAt q g R 1) (traceAt q g R (-1)) (traceAt q g R 2)
    (traceAt q g R (-2)) (chi q g (∑ x ∈ R, x))

set_option maxHeartbeats 1000000 in
theorem vanish (a b c d e : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) :
    recur5 (weave (2:ℂ) (a+b+c+d+e) (a⁻¹+b⁻¹+c⁻¹+d⁻¹+e⁻¹)
      (a^2+b^2+c^2+d^2+e^2) ((a⁻¹)^2+(b⁻¹)^2+(c⁻¹)^2+(d⁻¹)^2+(e⁻¹)^2)
      (a*b*c*d*e)) 1 a (a^2) (a^3) (a^4) (a^5) = 0 := by
  dsimp only [recur5,weave]
  field_simp
  ring

theorem sum_at_first {R : Keys} {x : F} (hr : R.card = 5) (hx : x ∈ R) :
    ∃ a b c d : F, ∀ {K : Type} [AddCommMonoid K] (f : F → K),
      (∑ v ∈ R, f v) = f x+f a+f b+f c+f d := by
  have he : (R.erase x).card = 4 := by rw [Finset.card_erase_of_mem hx,hr]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := Finset.card_eq_four.mp he
  have ha : a ∉ ({b,c,d} : Keys) := by simp [ab,ac,ad]
  have hb : b ∉ ({c,d} : Keys) := by simp [bc,bd]
  have hc : c ∉ ({d} : Keys) := by simpa using cd
  refine ⟨a,b,c,d,?_⟩
  intro K _ f
  rw [← Finset.add_sum_erase _ _ hx,eq,Finset.sum_insert ha,
    Finset.sum_insert hb,Finset.sum_insert hc,Finset.sum_singleton]
  simp only [add_assoc]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
