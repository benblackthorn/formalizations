module

public import Cyc22PaleyBandSevenParityProbe
public import Cyc22PaleyBandSevenParityCycle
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

variable {K : Type*} [Field K]

/-- The amplitude function may depend on the frequency. It is used
only at these four sites and is not divided by a chosen entry. -/
@[expose] def traceAt (S : Keys) (g f : F → K) (m : ℕ) : K :=
  ∑ x ∈ S, f x * g x ^ m

theorem tone_inj (w : Wave K) {k : F} (hk : k ≠ 0) :
    Function.Injective (tone w k) :=
  fun _ _ h => mul_left_cancel₀ hk (w.inj h)

theorem probe_cubic (S : Keys) (g f : F → K) (u v z : K)
    (h₀ : traceAt S g f 0 = 0) (h₁ : traceAt S g f 1 = 0)
    (h₂ : traceAt S g f 2 = 0) (h₃ : traceAt S g f 3 = 0) :
    (∑ x ∈ S, f x * (g x-u) * (g x-v) * (g x-z)) = 0 := by
  calc
    _ = traceAt S g f 3 - (u+v+z)*traceAt S g f 2 +
        (u*v+u*z+v*z)*traceAt S g f 1 - u*v*z*traceAt S g f 0 := by
        simp only [traceAt,Finset.mul_sum,← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h₀,h₁,h₂,h₃]; ring

theorem first_weight (p : Panel) {g f : F → K} (hi : Function.Injective g)
    (h₀ : traceAt p.points g f 0 = 0) (h₁ : traceAt p.points g f 1 = 0)
    (h₂ : traceAt p.points g f 2 = 0) (h₃ : traceAt p.points g f 3 = 0) :
    f p.a = 0 := by
  have h := probe_cubic p.points g f (g p.b) (g p.c) (g p.d) h₀ h₁ h₂ h₃
  have ha : p.a ∈ p.points := (p.mem _).mpr (.inl rfl)
  rw [Finset.sum_eq_single_of_mem _ ha] at h
  · have hd := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hi.ne p.ad))
    have hc := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr (hi.ne p.ac))
    exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr (hi.ne p.ab))
  · intro x hx hne
    rcases ((p.mem _).mp hx).resolve_left hne with rfl|rfl|rfl <;> simp

theorem cubic_free (p : Panel) {g f : F → K} (hi : Function.Injective g)
    (hl : ∃ x ∈ p.points, f x ≠ 0)
    (h₀ : traceAt p.points g f 0 = 0) (h₁ : traceAt p.points g f 1 = 0)
    (h₂ : traceAt p.points g f 2 = 0) (h₃ : traceAt p.points g f 3 = 0) :
    False := by
  obtain ⟨x,hx,hne⟩ := hl
  apply hne
  refine p.every (R := fun _ => True) trivial (fun _ _ => trivial)
    (fun y => f y = 0) ?_ x hx
  intro q _ he _
  rw [← he] at h₀ h₁ h₂ h₃
  exact first_weight q hi h₀ h₁ h₂ h₃

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
