module

public import ConductorDescent.Interval.StrictPossibilities
import ConductorDescent.Interval.StrictTwoLengths
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.ShortRows
import ConductorDescent.SmallNorm.Agreements

/-!
# The positive row with blocks of sizes seven and seventeen

At order twenty-five every nonidentity lag needs a seventeen-cycle. If the companion uses
only lengths eleven and thirteen, it forces one of these lengths
as well. If the companion repeats the first partition, the
seventeen-blocks give too many agreements in total.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

omit [Group G] in
private theorem agreements (n : Fintype.card G = 25) (h : Double k 7 17 A) :
    289 ≤ SmallNorm.agreements 17 (rowBag A) := by
  obtain ⟨a, _, b, _, eq⟩ := h.plus (by omega)
  have l := SmallNorm.agreements_add 17 (cycleBag 7 a) (cycleBag 17 b)
  rw [SmallNorm.agreements_cycle (by decide : Nat.Prime 17)] at l
  have r := SmallNorm.agreements_add 17 {1} (cycleBag 7 a + cycleBag 17 b)
  rw [eq]
  omega

private theorem both (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 25)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 7 17 A) (r : Double k 7 17 B) :
    False := by
  have cap (t : G) (ne : t ≠ 1) :
      powerCount 17 1 (rowBag (correctedList A B t)) ≤ 22 := by
    obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
    have cov := Cover.corrected (l.cover (by decide : 7 ∣ 119) (by decide))
      (r.cover (by decide) (by decide)) ko.pos.ne' pair.1 pair.2.1 t
    have only (x) (mem : x ∈ L) : x = 7 ∨ x = 17 := by
      obtain ⟨xp, xd, _⟩ := pack.part mem
      rcases cov.limit ko.pos.ne' pack mem with dv | small
      · rcases xp.dvd_mul.mp (show x ∣ 7 * 17 from dv) with d | d
        · exact .inl ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp d)
        exact .inr ((Nat.prime_dvd_prime_iff_eq xp (by decide)).mp d)
      exact .inl ((next least xp xd).resolve_right (by omega))
    obtain ⟨i, j, sum, bound⟩ := two_lengths pack ko.pos.ne' (by decide) (by decide) only
    omega
  have := SmallNorm.agreements_limit (A := A) (B := B) ko.pos pair.1 pair.2.1 _ cap
  have := agreements n l
  have := agreements n r
  omega

theorem no_seventeen (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 25)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 7 17 A) (s : Double k q r B) :
    False := by
  rcases s.below ko least n.le (swap_pair pair) (by omega) with cov | ⟨rfl, rfl, _⟩
  · have cap := l.capacity (c := 4) ko least (by omega) pair (by decide) (by
      intro t _ L pack size
      obtain ⟨top, _, gap⟩ := six ko least pack (by omega) size
      have mem := l.present ko.pos.ne' pair.1 pack (by omega)
      obtain ⟨u, other, d⟩ := cov.force ko.pos.ne' pair.2.1 (reverse pack) (by omega)
      obtain ⟨up, ud, _⟩ := pack.part other
      have ne : u ≠ 7 := by rintro rfl; exact (by decide : ¬7 ∣ 143) d
      have big := (next least up ud).resolve_left ne
      have := reserve_pair pack ko least other mem
        (by rintro rfl; exact (by decide : ¬17 ∣ 143) d)
      omega)
    omega
  exact both ko least n pair l s

end ConductorDescent.Interval.Strict
