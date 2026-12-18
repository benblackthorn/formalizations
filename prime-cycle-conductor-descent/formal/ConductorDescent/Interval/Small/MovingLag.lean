module

public import ConductorDescent.Interval.Small.Moving
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.ForcedCycle
import ConductorDescent.Interval.ListCycles

/-!
# What remains after removing the long cycle
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical Pointwise

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

variable [Group G]

theorem fixed (hk : 0 < k) (row : IsRow k A) (ap : ∀ x, A x ^ m = 1) (t : G) :
    powerCount m 1 (products t A) = Fintype.card G := by
  rw [power_matches hk row]
  simp [ap]

theorem remainder (ko : Odd k) (least : 5 = k.minFac) (qp : q.Prime) (odd : Odd q)
    (qsize : q = Fintype.card G + 1) (ap : ∀ x, A x ^ q = 1)
    (pair : (A, B) ∈ legendrePairs k G) {t : G}
    (cyc : Cycles k (rowBag (correctedList A B t))) :
    ∃ (a : ℂ) (Y : Multiset ℂ), a ^ q = (1 : ℂ) ∧ Cycles k Y ∧ Y.card = q ∧ Y.prod = 1 ∧
      rowBag (correctedList A B t) = cycleBag q a + Y := by
  have len := corrected_length A B t
  rcases base_or_few ko.pos qp cyc with ⟨a, aq, Y, cy, eq⟩ | few
  · have product := lag_product ko.pos pair.1 pair.2.1 t
    rw [eq, Multiset.prod_add, odd_cycle_product odd, aq, one_mul] at product
    rw [eq, Multiset.card_add, card_cycleBag] at len
    exact ⟨a, Y, aq, cy, by omega, product, eq⟩
  rw [corrected_count, fixed ko.pos pair.1 ap, ← least] at few
  omega

theorem pattern (ko : Odd k) (least : 5 = k.minFac) (cy : Cycles k X)
    (cases : X.card = 17 ∧ p = 5 ∧ r = 7 ∨ X.card = 19 ∧ p = 7 ∧ r = 5) :
    (∃ a, X = cycleBag X.card a) ∨ Three k r p p X := by
  have odd : Odd X.card := by
    rcases cases with h|h <;> rw [h.1] <;> decide
  have gap (q) (qp : Nat.Prime q) (qd : q ∣ k) (ne : q ≠ 5) : X.card < 3 * q := by
    have := Nat.minFac_le_of_dvd qp.two_le qd
    have : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) qp
    omega
  rcases odd_partition ko least (by decide) cy odd (by omega) gap with
      ⟨_, _, a, _, eq⟩ | ⟨v, w, vp, wp, low, order, sz, tri⟩
  · exact .inl ⟨a, eq⟩
  have := small_primes vp low (by omega)
  have := small_primes wp (by omega) (by omega)
  right
  rcases cases with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · obtain rfl : v = 5 := by omega
    obtain rfl : w = 7 := by omega
    obtain ⟨a, b, hb, _, ⟨c, d, e, he, f, hf, rfl⟩, rfl⟩ := tri
    exact ⟨d, f, hf, _, ⟨a, c, b, hb, e, he, rfl⟩, by ac_rfl⟩
  obtain rfl : v = 7 := by omega
  obtain rfl : w = 7 := by omega
  exact tri

end SingleShift

end ConductorDescent.Interval.Small
