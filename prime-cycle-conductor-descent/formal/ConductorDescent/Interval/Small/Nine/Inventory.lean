module

public import ConductorDescent.Interval.StrictDouble
import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PowerImages

/-!
# Signed rows on nine sites
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

private theorem one_of_triangle {a z : ℂ} (hk : 0 < k) (ha : a ∈ roots k)
    (cube : z ^ 3 = 1) (hit : z ∈ cycleBag 3 a) : 1 ∈ cycleBag 3 a :=
  cycle_mem (by decide) (letter_ne_zero hk.ne' ha)
    ((one_pow _).trans (cube.symm.trans (cycle_power (by decide) hit)))

theorem separate {a z : ℂ} (hz : IsPrimitiveRoot z 3) (qp : q.Prime) (ne : q ≠ 3)
    (h : z ∈ cycleBag q a) (h' : z ^ 2 ∈ cycleBag q a) : False := by
  have eq : z = z ^ 2 := equal_powers ((Nat.coprime_primes qp (by decide)).mpr ne) qp.pos
    ((cycle_power qp h).trans (cycle_power qp h').symm)
    (by rw [pow_right_comm z 2, hz.pow_eq_one, one_pow])
  exact (by decide : (1 : ℕ) ≠ 2) (hz.pow_inj (by decide) (by decide) (by rwa [pow_one]))

/-- Of two added cubic roots, at least one belongs to a triangle. -/
private theorem positive (ho : Odd k) (least : 3 = k.minFac) (len : X.card = 9)
    (legal : AllLetters k X) (sum : X.sum = 1) : 1 ∈ X := by
  let z := root 3
  have hz : IsPrimitiveRoot z 3 := root_primitive _ (by decide)
  let T := z ::ₘ z ^ 2 ::ₘ X
  have letters : AllLetters k T := by
    have ok : IsLetter k z := letter_of_dvd (least.symm ▸ Nat.minFac_dvd k) hz.pow_eq_one
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ok
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact letter_pow ok
    exact legal x hx
  have n : T.card = 11 := by simp [T, len]
  have zero : T.sum = 0 := by
    have h := hz.geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at h
    norm_num at h
    unfold T
    rw [Multiset.sum_cons, Multiset.sum_cons, sum]
    linear_combination h
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) : T.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  have x : z ∈ T := Multiset.mem_cons_self _ _
  have y : z ^ 2 ∈ T := Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have split := short_zero_cycles ho least _ letters (by omega) zero
  have one : 1 ∈ T := by
    rcases odd_partition ho least (by decide) split (by rw [n]; decide) (by omega) next with
      ⟨p, _, a, _, eq⟩ | ⟨r, s, rp, _, lo, le, size, shape⟩
    · exact (separate hz p (by omega) (a := a) (eq ▸ x) (eq ▸ y)).elim
    have ne : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ rp)
    obtain rfl : r = 3 := by omega
    obtain rfl : s = 5 := by omega
    obtain ⟨_, a, ha, Y, ⟨_, _, b, hb, c, _, rfl⟩, eq⟩ := shape
    rw [eq] at x y ⊢
    have tr (u : ℂ) (cu : u ^ 3 = 1) (mem : u ∈ cycleBag 3 a + (cycleBag 3 b + cycleBag 5 c)) :
        1 ∈ cycleBag 3 a + (cycleBag 3 b + cycleBag 5 c) ∨ u ∈ cycleBag 5 c := by
      simp only [Multiset.mem_add] at mem ⊢
      rcases mem with h | h | h
      · exact .inl (.inl (one_of_triangle ho.pos ha cu h))
      · exact .inl (.inr (.inl (one_of_triangle ho.pos hb cu h)))
      exact .inr h
    rcases tr z hz.pow_eq_one x with h | h
    · exact h
    rcases tr (z ^ 2) (by rw [pow_right_comm z 2, hz.pow_eq_one, one_pow]) y with h' | h'
    · exact h'
    exact (separate hz (by decide) (by decide) h h').elim
  have z1 := hz.ne_one (by decide)
  have z2 : z ^ 2 ≠ 1 := fun e => (by decide : ¬ 3 ∣ 2) (hz.dvd_of_pow_eq_one _ e)
  simpa [T, Ne.symm z1, Ne.symm z2] using one

theorem inventory (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    Double k 3 5 A ∨ Double k 3 7 A ∨ Double k 5 5 A := by
  obtain ⟨X, adj, split⟩ : ∃ X, Adjusted A X ∧ Cycles k X := by
    rcases sign with neg | pos
    · exact ⟨_, .inl ⟨neg, rfl⟩, completed_cycles ho least (by omega) legal neg⟩
    have letters := letters_rowBag A legal
    obtain ⟨Y, eq⟩ := Multiset.exists_cons_of_mem
      (positive ho least ((card_rowBag _).trans size) letters pos)
    have len := card_rowBag A
    rw [eq, Multiset.card_cons] at len
    have zero : Y.sum = 0 := by
      change (rowBag A).sum = 1 at pos
      rw [eq, Multiset.sum_cons] at pos
      exact add_eq_left.mp pos
    have small : AllLetters k Y := fun z hz => letters z
      (by rw [eq]; exact Multiset.mem_cons_of_mem hz)
    exact ⟨Y, .inr ⟨pos, eq⟩, short_zero_cycles ho least _ small (by omega) zero⟩
  have len := adj.size
  obtain ⟨r, s, rp, sp, lo, le, total, cycles⟩ :=
    sorted_two ho least split (by omega) ⟨X.card / 2, by omega⟩ (by omega)
  have h : Double k r s A := ⟨rp, sp, least.symm.trans_le lo, le, X, adj, cycles⟩
  have r4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ rp)
  rcases (show r = 3 ∨ r = 5 by omega) with rfl | rfl
  · rcases (show s = 5 ∨ s = 7 by omega) with rfl | rfl
    · exact .inl h
    exact .inr (.inl h)
  obtain rfl : s = 5 := by omega
  exact .inr (.inr h)

end ConductorDescent.Interval.Small.NineSites
