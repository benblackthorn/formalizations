module

public import ConductorDescent.Boundary.Splitting

/-!
# Powers on different prime cycles

Raising the entries of a p-cycle to a different prime power produces
p distinct values. Two such sets for distinct cycle lengths can have
at most one common value.
-/

public section

namespace ConductorDescent.Interval

open Boundary

variable {k p r : ℕ} {X : Multiset ℂ} {a : ℂ} {S : Finset ℂ}

theorem coprime_roots {m n : ℕ} {z : ℂ} (cop : m.Coprime n)
    (left : z ^ m = 1) (right : z ^ n = 1) : z = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one left)
    (orderOf_dvd_of_pow_eq_one right))

theorem cycle_image (rp : r.Prime) (hk : k ≠ 0) (ha : a ∈ roots k) (pp : p.Prime) (ne : p ≠ r)
    (sub : cycleBag p a ≤ X) (all : ∀ z ∈ X, z ^ r ∈ S) :
    ∃ A : Finset ℂ, A ⊆ S ∧ A.card = p ∧ ∀ z ∈ A, z ^ p = (a ^ p) ^ r := by
  refine ⟨powerImage r (cycleBag p a), ?_, distinct_powers hk rp pp ne _ ha, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    exact all y (Multiset.mem_of_le sub hy)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    rw [pow_right_comm, cycle_power pp hy]

theorem equal_powers {p q : ℕ} (cop : p.Coprime q) (pos : 0 < p)
    {x y : ℂ} (left : x ^ p = y ^ p) (right : x ^ q = y ^ q) : x = y := by
  by_cases nz : y = 0
  · rw [nz, zero_pow pos.ne'] at left
    exact (eq_zero_of_pow_eq_zero left).trans nz.symm
  exact (div_eq_one_iff_eq nz).mp (coprime_roots cop
    (by rw [div_pow, left, div_self (pow_ne_zero _ nz)])
    (by rw [div_pow, right, div_self (pow_ne_zero _ nz)]))

end ConductorDescent.Interval
