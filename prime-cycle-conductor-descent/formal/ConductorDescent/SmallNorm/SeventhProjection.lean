module

public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.SmallNorm.IntegralSums
import ConductorDescent.SmallNorm.PrimeSlices

/-!
# Projecting the seventh-root part of a companion

A unit exponent modulo seven preserves its squared modulus two.
The rotated sum cannot have real part one for any odd-order phase. Otherwise
subtracting one gives a unit with square minus one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k q : ℕ} {S : Finset (Fin 7)}

/-- Projection at another prime preserves the energy of the seventh-root part. -/
theorem projected_seventh (qp : q.Prime) (ne : q ≠ 7)
    (two : (seventhBag S).sum * star (seventhBag S).sum = 2) :
    let z := ((seventhBag S).map (· ^ q)).sum
    z * star z = 2 := by
  let c := fun i : Fin 7 => if i ∈ S then (1 : ℂ) else 0
  have coeff (i : Fin 7) : c i ∈ AddSubgroup.closure (roots 1) := by
    unfold c
    split
    · exact AddSubgroup.subset_closure (one_pow 1)
    exact zero_mem _
  have shape (η : ℂ) : wave c η = ∑ i ∈ S, η ^ i.val := by
    simp only [wave, c, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter]
  have first : wave c (root 7) = (seventhBag S).sum := shape _
  have second : wave c (root 7 ^ q) = ((seventhBag S).map (· ^ q)).sum := by
    rw [shape, seventhBag, Multiset.map_map]
    exact sum_congr rfl fun i _ => pow_right_comm _ _ _
  have cop : q.Coprime (7 * 1) := (Nat.coprime_primes qp (by decide : Nat.Prime 7)).mpr ne
  have hη : root 7 ∈ roots (7 * 1) := (root_primitive 7 (by decide)).pow_eq_one
  dsimp only
  rw [← second]
  exact move_two (by decide) coeff hη (by rwa [first]) cop Nat.modEq_one

private theorem not_i (ho : Odd k) {z : ℂ} (letter : z ∈ roots k) (sq : z ^ 2 = -1) :
    False := by
  have eq : (z ^ 2) ^ k = 1 := by rw [pow_right_comm, letter, one_pow]
  rw [sq, ho.neg_one_pow] at eq
  norm_num at eq

private theorem not_real_one (ho : Odd k) {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) (trace : z + star z = 2) : False := by
  have mem : z - 1 ∈ AddSubgroup.closure (roots k) :=
    sub_mem hz (AddSubgroup.subset_closure (one_pow k))
  have norm : (z - 1) * star (z - 1) = 1 := by
    rw [star_sub, star_one]
    linear_combination two - trace
  have sq : (z - 1) ^ 2 = -1 := by linear_combination z * trace - two
  rcases signed_root ho mem norm with pos | neg
  · exact not_i ho pos sq
  exact not_i ho neg (by rw [neg_sq, sq])

/-- The remaining real part equations after deletion of a full q-cycle
next to three or four seventh roots are both impossible. -/
theorem trace_obstruction (ho : Odd k) {z : ℂ} (hz : z ∈ AddSubgroup.closure (roots k))
    (two : z * star z = 2) (trace : z + star z = 2 ∨ z + star z = 3) : False := by
  rcases trace with t | t
  · exact not_real_one ho hz two t
  have eq : (z - 1) * (z - 2) = 0 := by linear_combination z * t - two
  rcases mul_eq_zero.mp eq with h | h
  · rw [sub_eq_zero.mp h] at two
    norm_num at two
  rw [sub_eq_zero.mp h] at two
  norm_num at two

end ConductorDescent.SmallNorm
