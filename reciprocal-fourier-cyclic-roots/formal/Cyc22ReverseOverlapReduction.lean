module

public import Cyc22ReverseOverlapBoth
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

/-! The extra integer factor at one is essential for X to the eleventh power, not the tenth. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

theorem lifted_cycle {q : C22ProjectiveRoot} {H : Fin 3 → F} {E : Fin 4 → F}
    {Y D : Keys} (z : Vanishes q H E Y D) {t u : F} (ht : t ∈ D) (hu : u ∈ D) :
    cycle11 ∣ integral H E Y t u := by
  obtain ⟨a, b⟩ := z t ht u hu
  apply cycle_dvd q
  · rw [specialized_det]
    exact a
  · rw [specialized_det]
    simpa only [one_pow] using b

theorem eleventh {P : ℤ[X]} (p : cycle11 ∣ P) {T : F[X]} (hT : X ∣ T - 1) :
    (X : F[X]) ^ 11 ∣ atRoot T P := by
  let : CharP F[X] 11 := charP_of_injective_ringHom (f := C) C_injective 11
  obtain ⟨Q, e⟩ := p
  rw [e, map_mul, cycle11, map_sub, map_pow, root_X, map_one]
  apply dvd_mul_of_dvd_left
  have h := pow_dvd_pow_of_dvd hT 11
  rw [sub_pow_char (p := 11), one_pow] at h
  exact h

theorem Vanishes.eleven {q : C22ProjectiveRoot} {H : Fin 3 → F} {E : Fin 4 → F}
    {Y D : Keys} (z : Vanishes q H E Y D) {t u : F} (ht : t ∈ D) (hu : u ∈ D)
    {T : F[X]} (hT : X ∣ T - 1) :
    (X : F[X]) ^ 11 ∣ (block (fun j => T ^ j.val) H E Y t u).det := by
  rw [← specialized_det]
  exact eleventh (lifted_cycle z ht hu) hT

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
