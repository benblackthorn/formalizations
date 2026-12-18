module

public import ConductorDescent.Interval.ProfileReflection
public import ConductorDescent.Interval.CrossTotals

/-!
# When exactly one row has two odd slots

The nonempty support has size 2p and overlap p at every nonidentity
lag. Its projected profile in any nontrivial abelian quotient has a
nonzero residue modulo p and cannot be preserved by reflection.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

open Finset
open scoped Classical

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {H : Type v} [CommGroup H] [Fintype H] {π : G →* H} {X : Finset G}

theorem lone_overlap (n : Fintype.card G = 4 * p - 1) (size : X.card = 2 * p)
    (dvd : ∀ t, p ∣ cross X t) (t : G) (ht : t ≠ 1) :
    cuts X X t = p := by
  have pos := cross_pos (S := X) (size ▸ (end_coprime n).2) ht
  have high := cross_bound X t
  have split := cross_small (dvd t) (by omega)
  have total := cross_add_overlap X t
  omega

theorem difference_annihilates (size : X.card = 2 * p)
    (dvd : ∀ t, p ∣ cross X t) (π : G →* H) (h : H) :
    p ∣ ∑ y, population π X y * population π X (y * h) := by
  rw [← fibre_cuts]
  apply dvd_sum
  intro t _
  exact (Nat.dvd_add_right (dvd t)).mp (by rw [cross_add_overlap, size]; exact dvd_mul_left _ _)

theorem difference_nonzero [Nontrivial H] (n : Fintype.card G = 4 * p - 1)
    (lo : 2 ≤ p) (size : X.card = 2 * p)
    (dvd : ∀ t, p ∣ cross X t) (onto : Function.Surjective π) :
    ¬ ∀ y, p ∣ population π X y := by
  intro zero
  obtain ⟨h, nh⟩ := exists_ne (1 : H)
  have value (t : G) (ht : t ∈ univ.filter (fun t => π t = h)) : cuts X X t = p := by
    apply lone_overlap n size dvd
    intro eq
    exact nh (((mem_filter.mp ht).2).symm.trans (by simp [eq]))
  have mod : p * p ∣ ∑ y, population π X y * population π X (y * h) :=
    dvd_sum fun y _ => Nat.mul_dvd_mul (zero y) (zero _)
  rw [← fibre_cuts, sum_congr rfl value, sum_const, smul_eq_mul] at mod
  have dv : p ∣ population π univ h :=
    (Nat.mul_dvd_mul_iff_right (by omega : 0 < p)).mp mod
  rw [population_equal onto] at dv
  have ndiv : p ∣ Fintype.card G :=
    (card_quotient onto).symm ▸ dv.trans (dvd_mul_left _ _)
  have one := Nat.eq_one_of_dvd_coprimes (end_coprime n).1 (dvd_refl _) ndiv
  omega

/-- Even a single nontrivial abelian quotient excludes a reflection. -/
theorem no_reflection [Nontrivial H] (pp : p.Prime) (n : Fintype.card G = 4 * p - 1)
    (size : X.card = 2 * p) (dvd : ∀ t, p ∣ cross X t) (onto : Function.Surjective π)
    (c : H) (symm : ∀ y, population π X y = population π X (c / y)) : False := by
  have cop : p.Coprime (Fintype.card H) :=
    (end_coprime n).1.coprime_dvd_right ⟨_, card_quotient onto⟩
  exact difference_nonzero n pp.two_le size dvd onto
    (reflected_profile pp cop _ (difference_annihilates size dvd π) c symm)

end ConductorDescent.Interval
