module

public import ConductorDescent.SmallNorm.TernarySpin

/-!
# Quotienting a profile by the cubic scalars

Multiply the profile by 1, 2 and 4 modulo seven and take the
least of the three encodings. The result is independent of the
common scalar chosen when normalizing a matching.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre Fin.CommRing

/-- Multiply each lag value by the selected cube root of unity modulo seven. -/
@[expose]
def scaled (P : Profile) (d : Fin 3) : Profile := fun i => 2 ^ d.val * P i

/-- Scale the packed profile by 2 or 4, restoring the offset after multiplication. -/
@[expose]
def times (x a : ℕ) := encode (a * (x + 4 * ones)) 0

/-- Least encoding among the three scalings by 1, 2 and 4 modulo seven. -/
@[expose]
def orbit (x : ℕ) := min (min x (times x 2)) (times x 4)

private theorem times_eq (P : Profile) (d : Fin 3) :
    times (bundle P) (2 ^ d.val) = bundle (scaled P d) := by
  have h : ∀ e : Fin 3, ∀ v : ZMod 7,
      digit (((2 ^ e.val * (digit v + 4 * 1) : ℕ) : ZMod 7) + (0 : ℕ)) =
        digit (2 ^ e.val * v) := by decide +kernel
  rw [times, bundle, ones_eq, number_mul, number_add, number_mul, encode_eq _ (by decide)]
  · simp only [Function.comp_apply, h]
    rfl
  intro i
  rw [Function.comp_apply]
  have bound : digit (P i) < 7 := ZMod.val_lt _
  have power : 2 ^ d.val ≤ 4 := (by decide : ∀ e : Fin 3, 2 ^ e.val ≤ 4) d
  exact (Nat.mul_le_mul power (by omega : digit (P i) + 4 * 1 ≤ 10)).trans (by decide)

private theorem orbit_eq (P : Profile) :
    orbit (bundle P) = min (min (bundle P) (bundle (scaled P 1))) (bundle (scaled P 2)) := by
  rw [orbit, show times (bundle P) 2 = _ from times_eq P 1,
    show times (bundle P) 4 = _ from times_eq P 2]

theorem orbit_scaled (P : Profile) (d : Fin 3) :
    orbit (bundle (scaled P d)) = orbit (bundle P) := by
  have a : scaled P 0 = P := by funext i; simp [scaled]
  have b : scaled (scaled P 1) 1 = scaled P 2 := by
    funext i
    exact (by decide : ∀ v : ZMod 7, 2 ^ 1 * (2 ^ 1 * v) = 2 ^ 2 * v) (P i)
  have c : scaled (scaled P 1) 2 = P := by
    funext i
    exact (by decide : ∀ v : ZMod 7, 2 ^ 2 * (2 ^ 1 * v) = v) (P i)
  have e : scaled (scaled P 2) 1 = P := by
    funext i
    exact (by decide : ∀ v : ZMod 7, 2 ^ 1 * (2 ^ 2 * v) = v) (P i)
  have f : scaled (scaled P 2) 2 = scaled P 1 := by
    funext i
    exact (by decide : ∀ v : ZMod 7, 2 ^ 2 * (2 ^ 2 * v) = 2 ^ 1 * v) (P i)
  fin_cases d
  · exact congrArg (fun x => orbit (bundle x)) a
  · change orbit (bundle (scaled P 1)) = _
    rw [orbit_eq, orbit_eq P, b, c]
    omega
  change orbit (bundle (scaled P 2)) = _
  rw [orbit_eq, orbit_eq P, e, f]
  omega

theorem Aligned.orbits {P Q : Profile} {j : Fin 10} (a : Aligned P Q j)
    (s : Fin 10) (d e : Fin 3) :
    orbit (spin (bundle (scaled P d)) (s + j)) =
      orbit (ceiling - spin (bundle (scaled Q e)) s) := by
  have b : Aligned (scaled P e) (scaled Q e) j := by
    intro i
    rw [scaled, scaled, ← mul_add, a i, mul_zero]
  have eq := b.keys s
  rw [show ceiling - spin (bundle (scaled Q e)) s =
    spin (bundle (scaled P e)) (s + j) by omega, spin_eq, spin_eq]
  exact (orbit_scaled (fun i => P (i - (s + j))) d).trans
    (orbit_scaled (fun i => P (i - (s + j))) e).symm

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
