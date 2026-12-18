module

public import ConductorDescent.Interval.Small.Eleven.Average
import ConductorDescent.Interval.PowerImages

/-!
# The orders of labels on two prime cycles
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem opposite (ho : Odd k) (ha : z ∈ roots k) (ne : z ≠ 1) : z ≠ z⁻¹ := by
  intro eq
  apply ne
  apply coprime_roots (Nat.coprime_two_left.mpr ho) _ ha
  rw [pow_two]
  conv_lhs => rhs; rw [eq]
  exact mul_inv_cancel₀ (letter_ne_zero ho.pos.ne' ha)

theorem distinct (ho : Odd k) (pp : p.Prime) (rp : r.Prime) (diff : p ≠ r)
    (ha : a ∈ roots k)
    (closed : ∀ z ∈ cycleBag p a, z⁻¹ ∈ cycleBag p a + cycleBag r b) :
    a ^ p = 1 := by
  have nz := letter_ne_zero ho.pos.ne' ha
  by_contra ne
  have other (z) (h : z ∈ cycleBag p a) : (z ^ r)⁻¹ = b ^ r := by
    rcases Multiset.mem_add.mp (closed _ h) with l | s
    · have eq := cycle_power pp l
      rw [inv_pow,cycle_power pp h] at eq
      exact (opposite ho (letter_pow ha) ne eq.symm).elim
    rw [← inv_pow]
    exact cycle_power rp s
  have u := other a (cycle_mem pp nz rfl)
  have v := other (a * root p) (cycle_mem pp nz (by
    rw [mul_pow,(root_primitive p pp.ne_zero).pow_eq_one,mul_one]))
  have e := inv_injective (v.trans u.symm)
  rw [mul_pow] at e
  have power := mul_left_cancel₀ (pow_ne_zero _ nz) (e.trans (mul_one _).symm)
  have dv := (root_primitive p pp.ne_zero).dvd_of_pow_eq_one _ power
  exact diff ((Nat.prime_dvd_prime_iff_eq pp rp).mp dv)

theorem mixed_order (ho : Odd k) (pp : p.Prime) (rp : r.Prime) (diff : p ≠ r)
    (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : X = cycleBag p a + cycleBag r b) (closed : ∀ z ∈ X, z⁻¹ ∈ X)
    (hz : z ∈ X) : z ^ (p*r) = 1 := by
  have l := distinct (b := b) ho pp rp diff ha fun x hx => by
    rw [← eq]
    exact closed x (by rw [eq]; exact Multiset.mem_add.mpr (.inl hx))
  have s := distinct (b := a) ho rp pp diff.symm hb fun x hx => by
    rw [add_comm,← eq]
    exact closed x (by rw [eq]; exact Multiset.mem_add.mpr (.inr hx))
  rw [eq] at hz
  rcases Multiset.mem_add.mp hz with h | h
  · rw [pow_mul,cycle_power pp h,l,one_pow]
  rw [mul_comm,pow_mul,cycle_power rp h,s,one_pow]

end ConductorDescent.Interval.Small.ElevenSites
