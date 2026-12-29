module

public import Cyc22EraseFourTrunk

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

variable {R : Type*} [CommRing R]

/-- Sixth-power term of the scaled exponential series. -/
@[expose] def E6 (a : R) := 1012500*a^6
/-- Horner tail of the scaled exponential starting at degree five. -/
@[expose] def E5 (z a : R) := 202500*a^5 + z*E6 a
/-- Horner tail of the scaled exponential starting at degree four. -/
@[expose] def E4 (z a : R) := 33750*a^4 + z*E5 z a
/-- Horner tail of the scaled exponential starting at degree three. -/
@[expose] def E3 (z a : R) := 4500*a^3 + z*E4 z a
/-- Horner tail of the scaled exponential starting at degree two. -/
@[expose] def E2 (z a : R) := 450*a^2 + z*E3 z a
/-- Horner tail of the scaled exponential starting at degree one. -/
@[expose] def E1 (z a : R) := 30*a + z*E2 z a

/-- Degree-six expansion of the exponential with argument scaled by thirty. -/
@[expose] def series (z a : R) := 1 + z*E1 z a

theorem sum_series (z a b : R) :
    ∃ k : R, series z a * series z b = series z (a+b) + z^7 * k := by
  refine ⟨30*a*E6 b + 450*a^2*E5 z b + 4500*a^3*E4 z b +
      33750*a^4*E3 z b + 202500*a^5*E2 z b + 1012500*a^6*E1 z b, ?_⟩
  unfold series E1 E2 E3 E4 E5 E6
  ring

theorem series_pow (z : R) (n : ℕ) :
    ∃ k : R, series z 1 ^ n = series z (n:R) + z^7 * k := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    rw [Nat.cast_zero,pow_zero]
    unfold series E1 E2 E3 E4 E5 E6
    ring
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨k,g⟩ := sum_series z (n:R) 1
    refine ⟨k + u*series z 1,?_⟩
    rw [pow_succ,h,Nat.cast_succ,add_mul,g]
    ring

/-- Selection of one coordinate from a triple by its slot. -/
@[expose] def slot {α : Type*} (x y z : α) (k : Key) : α :=
  if k = 0 then x else if k = 1 then y else z

/-- The same anchor is used throughout. Slots 0,1,2 are just
coordinates, not reductions or reorderings of the original row labels. -/
@[expose] def atoms (h m : Vec R) (v : R) (n : ℕ) : Ray R :=
  (fun i => h i ^ n - v ^ n, fun j => m j ^ n)

theorem enter (z : R) (m h : Vec ℕ) (v : ℕ) :
    ∃ D : Patch3 R,
      (fun j i => series z 1 ^ (m j * h i) - series z 1 ^ (m j * v)) =
        front z (atoms (fun i => (h i : R)) (fun j => (m j : R)) (v:R)) D := by
  let g := fun n : ℕ => Classical.choose (series_pow z n)
  have e (n : ℕ) : series z 1 ^ n = series z (n:R) + z^7*g n :=
    Classical.choose_spec (series_pow z n)
  refine ⟨fun j i => g (m j*h i) - g (m j*v), ?_⟩
  funext j i
  rw [e,e,Nat.cast_mul,Nat.cast_mul]
  simp only [front,trunk,addRay,atoms,dilate,series,E1,E2,E3,E4,E5,E6]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
