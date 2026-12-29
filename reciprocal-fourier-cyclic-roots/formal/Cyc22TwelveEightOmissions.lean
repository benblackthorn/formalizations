module

public import Cyc22TwelveEightSamples

/-! One scalar at each of the three omitted physical row residues. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F} {A B : Signal}

theorem Frame.at_omission (fr : Frame U V X t h)
    (g : ChannelsAt q X {t} (keys V 0) (keys V 1) A B) {x : F} (hx : x ∈ Xᶜ) :
    Plane.shift q h B t * response q V h (x - t) = signal q (Plane.shift q h A) 0 := by
  have nz : Plane.shift q h A x = 0 := by
    by_contra e
    exact Finset.mem_compl.mp hx (Plane.shift_within q h g.left x e)
  have eq := zero_sample q (fr.sample g) x
  rw [nz, mul_zero] at eq
  exact (sub_eq_zero.mp eq.symm).symm

/-- Common value on the actual three omissions, with the original minority and missing key. -/
abbrev Same (q : C22ProjectiveRoot) (V : Shore) (X : Keys) (t h : F) : Prop :=
  ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, response q V h (x - t) = response q V h (y - t)

theorem Frame.equal_readings (fr : Frame U V X t h)
    (g : ChannelsAt q X {t} (keys V 0) (keys V 1) A B) : Same q V X t h := by
  intro x hx y hy
  exact mul_left_cancel₀ (fr.scalar_ne g)
    ((fr.at_omission g hx).trans (fr.at_omission g hy).symm)

theorem actual_three (m : (U, V) ∈ branch q 8 0) :
    ∃ (X : Keys) (t h : F), Frame U V X t h ∧ Same q V X t h := by
  obtain ⟨X, t, h, fr, _, _, g⟩ := read_frame m
  exact ⟨X, t, h, fr, fr.equal_readings g⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
