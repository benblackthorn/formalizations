module

public import ConductorDescent.Interval.StrictPossibilities
import ConductorDescent.Interval.StrictSeventeen
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.Interval.StrictTwoLengths
import ConductorDescent.Interval.ShortRows

/-!
# The common prime at odd orders

After the seventeen test, an unequal pair would have
lengths eleven and thirteen. The five-label bound excludes
six cycles at a lag. Equal lengths in each row then imply
a common sign. The positive sign is arithmetically impossible.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r a b : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem Double.equal (h : Double k q r A) (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G) (s : Double k a b B) :
    q = r := by
  rcases h.options ko least hi pair with done | ⟨rfl, rfl⟩ | ⟨rfl, rfl, n⟩
  · exact done
  · have := h.total
    rcases s.below ko least hi (swap_pair pair) (by omega) with cov | ⟨rfl, rfl, n⟩
    · have cap := h.capacity (c := 4) ko least (by omega) pair (by decide) (by
        intro t _ L pack size
        have cover := Cover.corrected (h.cover (by decide) (by decide)) cov
          ko.pos.ne' pair.1 pair.2.1 t
        exact four ko least (by decide : ¬ 7 ∣ 143) pack cover (by omega) size)
      omega
    exact (no_seventeen ko least n (swap_pair pair) s h).elim
  exact (no_seventeen ko least n pair h s).elim

private theorem positive (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G)
    (l : Double k q q A) (r : Double k q q B) (n : q + q + 1 = Fintype.card G) :
    False := by
  have low := (l.lower least)
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  obtain ⟨L, pack, size⟩ := lag_packing ko least (by omega) pair ne
  have cov := Cover.corrected (l.cover (dvd_refl _) (dvd_refl _))
    (r.cover (dvd_refl _) (dvd_refl _)) ko.pos.ne' pair.1 pair.2.1 t
  have only (x) (mem : x ∈ L) : x = 7 ∨ x = q := by
    obtain ⟨xp, xd, _⟩ := pack.part mem
    rcases cov.limit ko.pos.ne' pack mem with dv | small
    · exact .inr ((Nat.prime_dvd_prime_iff_eq xp l.left).mp dv)
    exact .inl ((next least xp xd).resolve_right (by omega))
  obtain ⟨i, j, sum, _⟩ := two_lengths pack ko.pos.ne' (by decide) l.left only
  have := primes l.left (l.lower least) (by omega)
  rcases show q = 7 ∨ q = 11 by omega with rfl | rfl <;> omega

theorem regular (ko : Odd k) (least : 7 = k.minFac)
    (hi : Fintype.card G ≤ 25) (pair : (A, B) ∈ legendrePairs k G)
    (l : Double k q r A) (s : Double k a b B) :
    q = r ∧ q = a ∧ q = b ∧ q + q = Fintype.card G + 1 := by
  obtain rfl := l.equal ko least hi pair s
  obtain rfl := s.equal ko least hi (swap_pair pair) l
  have := primes l.left (l.lower least) (by have := l.total; omega)
  have := primes s.left (s.lower least) (by have := s.total; omega)
  have := l.total
  have := s.total
  obtain rfl : q = a := by omega
  exact ⟨rfl, rfl, rfl, l.total.resolve_right (positive ko least hi pair l s)⟩

end ConductorDescent.Interval.Strict
