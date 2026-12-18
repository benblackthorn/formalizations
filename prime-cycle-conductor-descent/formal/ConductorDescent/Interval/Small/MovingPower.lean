module

public import ConductorDescent.Interval.Small.MovingArithmetic
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.Interval.AssemblyBags

/-!
# Choosing a power which isolates one digit
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

theorem pick (hk : 0 < k) (row : IsRow k B) (pp : p.Prime) (pos : 0 < q)
    (cop : q.Coprime p) :
    ∃ m : ℕ, q ∣ m ∧ (∀ x, (B x ^ m) ^ p = 1) ∧
      (p ∣ m → powerCount m 1 (rowBag B) < Fintype.card G) := by
  let good (d : ℕ) := 0 < d ∧ q ∣ d ∧ ∀ x, (B x ^ d) ^ p = 1
  have some : ∃ d, good d := by
    refine ⟨k * q, Nat.mul_pos hk pos, dvd_mul_left _ _, fun x => ?_⟩
    rw [pow_mul, show B x ^ k = 1 from row x, one_pow, one_pow]
  obtain ⟨positive, dv, ht⟩ := Nat.find_spec some
  refine ⟨_, dv, ht, ?_⟩
  intro pd
  rw [power_sites, ← card_univ]
  apply lt_of_le_of_ne (card_filter_le _ _)
  intro ht'
  have eq := card_filter_eq_iff.mp ht'
  obtain ⟨v, hv⟩ := pd
  have lt : v < Nat.find some := by
    have h : 2 * v ≤ p * v := Nat.mul_le_mul_right _ pp.two_le
    omega
  apply (Nat.find_min some lt)
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hv; omega),
    cop.dvd_of_dvd_mul_left (by rw [← hv]; exact dv), ?_⟩
  intro x
  rw [← pow_mul, mul_comm v, ← hv]
  exact eq x (mem_univ _)

theorem corrected_powers [Group G] {t : G} (ap : ∀ x, A x ^ m = 1) (bp : ∀ x, (B x ^ m) ^ p = 1) :
    ∀ z ∈ rowBag (correctedList A B t), (z ^ m) ^ p = 1 := by
  rw [Assembly.corrected]
  intro z hz
  rcases Multiset.mem_add.mp hz with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
      rw [mul_pow, ← star_pow, ap, ap, star_one, one_mul, one_pow]
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
    rw [mul_pow, ← star_pow, mul_pow, ← star_pow, bp, bp, star_one, one_mul]
  have : z = 1 := by simpa using h
  rw [this, one_pow, one_pow]


end SingleShift

end ConductorDescent.Interval.Small
