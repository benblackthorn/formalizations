module

public import ConductorDescent.Interval.Small.SinglePower
public import ConductorDescent.Interval.Small.ShortFives
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.Forty

/-!
# Even rows between fourteen and eighteen at least prime five
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

theorem five_rows (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 14 ∨ Fintype.card G = 16 ∨ Fintype.card G = 18)
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    (∃ q, Single k q A) ∨
      ∃ q r X, Adjusted A X ∧ Three k 5 q r X ∧ (q = 5 ∨ q = 7) ∧
        (r = 5 ∨ r = 7) ∧ q ≤ r ∧ 5 + q + r = X.card := by
  obtain ⟨X, adj, cy⟩ := adjusted_of_bound ko least (by decide) (by omega) (by omega) row sign
  have := adj.size
  have odd : Odd X.card := ⟨X.card / 2, by omega⟩
  have gap (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 5) : X.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    have : r ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) rp
    omega
  rcases odd_partition ko least (by decide) cy odd (by omega) gap with
      ⟨p, d, a, ha, eq⟩ | ⟨q, r, qp, rp, lo, sort, len, tri⟩
  · exact .inl ⟨X.card, p, d, a, ha, eq ▸ adj⟩
  have := small_primes qp lo (by omega)
  have := small_primes rp (by omega) (by omega)
  exact .inr ⟨q, r, X, adj, tri, by omega, by omega, sort, len⟩

variable [Group G]

theorem no_positive_single (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 14 ∨ Fintype.card G = 16 ∨ Fintype.card G = 18)
    (pair : (A, B) ∈ legendrePairs k G) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Single k m A) (len : m + 1 = Fintype.card G) : False := by
  have split := five_lags ko least (by omega) pair
  rcases five_rows ko least n pair.2.1 sb with ⟨r, b⟩ | ⟨q, r, X, adj, tri, hq, hr, _, _⟩
  · have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨t, ne⟩ := exists_ne (1 : G)
    exact no_short_single ko (by omega) (by omega) pair s b (split t ne) len
  have qp : q.Prime := by rcases hq with rfl | rfl <;> decide
  have rp : r.Prime := by rcases hr with rfl | rfl <;> decide
  exact no_long_single ko (by omega) pair split s len adj
    (tri.vanish (by decide) qp rp ((Nat.coprime_primes s.prime (by decide)).mpr (by omega))
      ((Nat.coprime_primes s.prime qp).mpr (by omega))
      ((Nat.coprime_primes s.prime rp).mpr (by omega)))

end ConductorDescent.Interval.Small
