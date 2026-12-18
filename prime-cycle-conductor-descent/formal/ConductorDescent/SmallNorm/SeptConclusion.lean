module

import ConductorDescent.SmallNorm.SeptExterior
public import ConductorDescent.SmallNorm.SeptPrincipal
import ConductorDescent.SmallNorm.FibreComparison

/-!
# The obstruction at seven

Apply the principal congruence in the clock supplied by the
three comparisons. Recompute the two original words there.
The principal keys are complementary, so the single-edge test
is available whenever a row uses four classes. This removes all
exterior discrepancies and restores the full obstruction.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

theorem impossible (odd : Odd k) (three : 3 ∣ k) (seven : 7 ∣ k)
    (size : Fintype.card G = 10) (left : Inventory k (rowBag A))
    (right : Inventory k (rowBag B)) (h : Uniform A B)
    (base : ∀ d t, check (seed t) d = true) (all : ∀ d, Complete d) : False := by
  obtain ⟨d, e, c⟩ := clock size
  obtain ⟨f, cf, ok⟩ := principal_clock odd three seven c left right h (all d)
  obtain ⟨x, m, H, w, a, sp, tw, sw⟩ := fixed_word cf odd three left (all d) (base d)
  obtain ⟨y, n, K, z, b, sq, tz, sz⟩ := fixed_word cf odd three right (all d) (base d)
  have sum := principal_add (read_loops d a sp) (read_loops d b sq) (ok x y)
  have first : firstTest (useFilter d) (principal (loops (record d w))) = true :=
    ((Bool.and_eq_true _ _).mp tw).1
  have second : firstTest (useFilter d) (principal (loops (record d z))) = true :=
    ((Bool.and_eq_true _ _).mp tz).1
  obtain ⟨high, large, _⟩ := first_pair sum first second
  rw [firstTest, Bool.and_eq_true, bne_iff_ne] at first
  apply incompatible_of_balanced (ok x y) _ a b sp sq tw tz
  intro q hq ne
  by_cases inside : q ^ 21 = 1
  · exact interior cf h (ok x y) ne inside
  exact exterior seven cf h a b sp sq sum first.1 (fun hm => sw hm high)
    (fun hn => sz hn large) hq ne inside

theorem short_impossible (odd : Odd k) (three : 3 ∣ k) (seven : 7 ∣ k)
    (size : Fintype.card G = 10) (small : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) (base : ∀ d t, check (seed t) d = true)
    (all : ∀ d, Complete d) : False := by
  have primes (p : ℕ) (hp : p.Prime) (hd : p ∣ k) : p = 3 ∨ p = 5 ∨ p = 7 := by
    obtain ⟨i, eq⟩ := odd.of_dvd_nat hd
    have := small p hp hd
    have := hp.two_le
    omega
  exact impossible odd three seven size (inventory left) (inventory right)
    (uniform odd.pos three seven primes pair) base all

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
