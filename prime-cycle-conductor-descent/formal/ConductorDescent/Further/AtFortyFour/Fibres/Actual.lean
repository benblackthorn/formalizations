module

public import ConductorDescent.Further.AtFortyFour.Fibres.FibreEnergy
public import ConductorDescent.Interval.SpectrumCharacter
import ConductorDescent.Interval.SpectrumSlices

/-!
# Cell transforms at a complex character

Irreducibility at the coprime time prime forces a vanishing Fourier
sum to have the same coefficient at all eleven positions.
-/

public section

namespace ConductorDescent.FortyFour

open Finset Boundary Interval.Spectrum

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {m n : ℕ}

/-- The actual complex letter of the higher row at position `j` of fibre `c`. -/
@[expose]
noncomputable def tone (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) : ℂ :=
  powerRow H.root H.high (f.point (c,j))

/-- The complex Fourier sum on the cell of fibre `c` with exponent congruent to `b` modulo `m`. -/
@[expose]
noncomputable def block (H : Higher 3 n G) (f : Chart k G) (c : I) (b : ZMod m) : ℂ :=
  ∑ j, if (code H f c j : ZMod m) = b then χ j * tone H f c j else 0

variable {H : Higher 3 n G} {f : Chart k G} {c : I} {b : ZMod m}

theorem tone_root (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) :
    tone H f c j ∈ roots (3^(n+2)) := H.pair.1.2.1 _

theorem tone_ne (H : Higher 3 n G) (f : Chart k G) (c : I) (j : J) :
    tone H f c j ≠ 0 := letter_ne_zero (by positivity) (tone_root H f c j)

theorem same_slice (h : block H f c b = 0) (i j : J) :
    (if (code H f c i : ZMod m) = b then tone H f c i else 0) =
    (if (code H f c j : ZMod m) = b then tone H f c j else 0) := by
  let e (a : J) : ℤ := if (code H f c a : ZMod m) = b then 1 else 0
  have cop : Nat.Coprime 11 (3^(n+2)) :=
    Nat.Coprime.pow_right _ (by decide)
  have hz : (∑ a, (e a : ℂ) * (χ a * tone H f c a)) = 0 := by
    simp only [e, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    exact h
  have eq := slice (by decide) (by positivity) cop character_root
    (tone_root H f c) e hz (character_root i) (character_root j)
  simpa [character_injective.eq_iff, e, ite_mul] using eq

theorem block_vanish (none : ∀ j, (code H f c j : ZMod m) ≠ b) :
    block H f c b = 0 := by simp [block, none]

theorem block_ne {i : J} (hit : (code H f c i : ZMod m) = b) :
    block H f c b ≠ 0 := by
  intro h
  have eq (j : J) : tone H f c j = tone H f c i := by
    have v := same_slice h j i
    rw [ite_eq_left hit] at v
    split at v
    · exact v
    exact (tone_ne H f c i v.symm).elim
  exact varies H f c fun j => (eq j).trans (eq 0).symm

end ConductorDescent.FortyFour
