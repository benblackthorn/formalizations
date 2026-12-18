module

public import ConductorDescent.Interval.GramNeighbors

/-!
# Summing the original generators

The total in the simple-root coordinates has pairings divisible
by the row sum. Its coefficients have gcd one, as seen by testing
the two integral linear forms given by the constant vector and the
specified image vector.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I]

/-- The total coefficient of a given simple root. -/
@[expose]
def total (c : I → V I → ℤ) (x : V I) : ℤ := ∑ i, c i x

namespace Data

variable {A : Data I} {S : Finset (V I)} {c : I → V I → ℤ}

theorem sum_atoms (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) :
    A.B (combine S (total c)) = A.B (∑ i, atom i) := by
  have eq : combine S (total c) = ∑ i, combine S (c i) := by
    ext j
    simp only [combine, total, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_comm
  rw [eq, map_sum, map_sum]
  exact sum_congr rfl (fun i _ => rep i)

theorem weight (A : Data I) (x : V I) :
    A.B x (∑ i, atom i) = (∑ i, x i) * A.R := by
  calc
    _ = A.B (∑ i, x i • atom i) (∑ i, atom i) := by rw [decompose]
    _ = _ := by
      rw [map_sum A.B, LinearMap.sum_apply, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [map_smul A.B, LinearMap.smul_apply, smul_eq_mul, map_sum, A.row]

theorem null_constant (A : Data I) {x : V I} (zero : A.B x = 0) :
    read (fun _ => 1) x = 0 := by
  have h := A.weight x
  rw [zero, LinearMap.zero_apply] at h
  have pos : (A.R : ℤ) ≠ 0 := by have := A.high; omega
  simpa [read] using (mul_eq_zero.mp h.symm).resolve_right pos

private theorem reads {v : I → ℕ} (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i))
    (kill : ∀ x, A.B x = 0 → read v x = 0) :
    (∑ x ∈ S, total c x * read v x) = ((∑ i, v i : ℕ) : ℤ) := by
  have eq := kill (combine S (total c) - ∑ i, atom i)
    (by rw [map_sub, sum_atoms rep, sub_self])
  rw [map_sub, sub_eq_zero] at eq
  simpa only [combine, map_sum, map_smul, smul_eq_mul, read_atom, Nat.cast_sum] using eq

/-- Divisibility of a multiple of all the coordinates descends to
the multiplier, by Bézout's identity. -/
theorem divides (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i))
    {d k : ℤ} (each : ∀ x ∈ S, d ∣ k * total c x) : d ∣ k := by
  have apply_read (v : I → ℕ) (kill : ∀ x, A.B x = 0 → read v x = 0) :
      d ∣ k * ((∑ i, v i : ℕ) : ℤ) := by
    rw [← reads rep kill, mul_sum]
    apply dvd_sum
    intro x hx
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (each _ hx) _
  have first : d ∣ k * (Fintype.card I : ℤ) := by
    simpa using apply_read (fun _ => 1) (fun _ h => A.null_constant h)
  have second := apply_read A.v (fun x h => A.kills x
    (by rw [h, LinearMap.zero_apply]))
  have bezout := Nat.gcd_eq_gcd_ab (Fintype.card I) (∑ i, A.v i)
  rw [show Nat.gcd _ _ = 1 from A.cop, Nat.cast_one] at bezout
  rw [← mul_one k, bezout, mul_add, ← mul_assoc, ← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left first _) (dvd_mul_of_dvd_left second _)

end Data

end ConductorDescent.Interval.Gram
