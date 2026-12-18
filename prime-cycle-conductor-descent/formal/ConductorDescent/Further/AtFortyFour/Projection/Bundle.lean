module

public import ConductorDescent.Further.AtFortyFour.Fibres.BlockIdentity
import ConductorDescent.Interval.SpectrumSlices

/-!
# A cell on the quotient by a period

At each position the coefficient is zero, a single phase, or the
sum of two phases of odd order. An empty position and an occupied
position therefore give unequal coefficients.
-/

public section

namespace ConductorDescent.FortyFour

open Finset Interval.Spectrum

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

namespace Lift

private theorem odd_two {a b : ℂ} (ha : a ∈ roots (3^(n+2))) (hb : b ∈ roots (3^(n+2))) :
    a+b ≠ 0 := by
  intro e
  change a ^ (3^(n+2)) = 1 at ha
  change b ^ (3^(n+2)) = 1 at hb
  have odd : Odd (3^(n+2)) := Odd.pow (by decide : Odd (3 : ℕ))
  rw [eq_neg_of_add_eq_zero_left e, odd.neg_pow, hb] at ha
  norm_num at ha

/-- The exponent residues modulo nine obtained from the first two ternary digits. -/
abbrev Nine := ZMod 9

variable {H : Higher 3 n G} {f : Chart k G} {c t : I} {b : Nine}

private theorem slice_pair (h : block H f c b + block H f t b = 0) (i j : J) :
    restricted H f c b i + restricted H f t b i =
    restricted H f c b j + restricted H f t b j := by
  let row (a : Bool) : I := if a then c else t
  let w (x : Bool × J) := χ x.2
  let z (x : Bool × J) := tone H f (row x.1) x.2
  let e (x : Bool × J) : ℤ := if (code H f (row x.1) x.2 : Nine) = b then 1 else 0
  have cop : Nat.Coprime 11 (3^(n+2)) := Nat.Coprime.pow_right _ (by decide)
  have hz : (∑ x, (e x : ℂ) * (w x * z x)) = 0 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, row, w, z, ite_true,
      Bool.false_eq_true, ite_false, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul,
      one_mul, zero_mul]
    exact h
  have eq := slice (w := w) (z := z) (by decide) (by positivity : 0 < 3^(n+2)) cop
    (fun _ => character_root _) (fun _ => tone_root H f _ _) e hz
    (character_root i) (character_root j)
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, w, e, z, row, character_injective.eq_iff,
    ite_mul, restricted] using eq

theorem bundle_ne {i j : J} (hit : (code H f c i : Nine) = b)
    (gap : (code H f c j : Nine) ≠ b) (gap' : (code H f t j : Nine) ≠ b) :
    ∑ a ∈ ({c,t} : Finset I), block H f a b ≠ 0 := by
  by_cases eq : c = t
  · subst t
    simpa using block_ne hit
  rw [sum_pair eq]
  intro h
  have z := slice_pair h i j
  simp only [restricted, ite_eq_left hit, ite_eq_right gap, ite_eq_right gap', add_zero] at z
  split at z
  · exact odd_two (tone_root H f c i) (tone_root H f t i) z
  exact tone_ne H f c i (by simpa using z)

end Lift

end ConductorDescent.FortyFour
