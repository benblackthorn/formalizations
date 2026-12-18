module

public import ConductorDescent.Interval.Upper.AloneCount
import ConductorDescent.Interval.ShortRows

/-!
# Eliminating all cycles beyond thirteen at the last three orders
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

namespace Triple

theorem mixed_edge (w : Triple k A) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) :
    ∃ i j, w.width i ≠ w.width j := by
  by_cases h : w.q = w.r
  · exact ⟨1, 2, fun e => mixed ⟨h, e⟩⟩
  exact ⟨0, 1, h⟩

theorem product_bound (two : w.TwoPrimes) (u : Located w) {i j : Fin 3}
    (diff : w.width i ≠ w.width j) : 120 ≤ (u.sites i).card * (u.sites j).card := by
  have l := u.lower i
  have r := u.lower j
  rcases two i with a | a
  · exact Nat.mul_le_mul (by omega : 10 ≤ (u.sites i).card)
      (by have := two j; omega : 12 ≤ (u.sites j).card)
  exact Nat.mul_le_mul (by omega : 12 ≤ (u.sites i).card)
    (by have := two j; omega : 10 ≤ (u.sites j).card)

end Triple

variable [Group G] {L : List ℕ} {t : G}

theorem only_two (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38)
    (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) (v : Triple k B)
    (pack : Time.Packing k (rowBag (correctedList A B t)) L) :
    ∀ q ∈ L, q = 11 ∨ q = 13 := by
  intro q mem
  by_cases dv : q ∣ 143
  · obtain ⟨qp, _⟩ := pack.part mem
    rcases qp.dvd_mul.mp (show q ∣ 11 * 13 from dv) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h)
    exact .inr ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h)
  obtain ⟨u⟩ := locate w
  obtain ⟨y⟩ := locate v
  have left := w.two_primes b pair n
  have right := v.two_primes b (swap_pair pair) n
  obtain ⟨i, j, diff⟩ := w.mixed_edge mixed
  have ne : i ≠ j := fun h => diff (congrArg w.width h)
  have iso := alone b pair left right u y pack mem dv ne
  have upper := Time.capacity (u.apart i j ne) (cross_small b pair n left right u y iso diff)
  have lower := Triple.product_bound left u diff
  omega

end ConductorDescent.Interval.Upper
