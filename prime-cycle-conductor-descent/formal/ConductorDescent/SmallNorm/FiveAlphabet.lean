module

public import ConductorDescent.Interval.Threshold
import Mathlib.Data.Nat.MaxPrimeFac

/-!
# The squarefree orders relevant at length forty

The three-prime threshold leaves only orders divisible by both five
and seven. Removing the largest prime preserves both factors until
the alphabet has order thirty-five.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k m n r : ℕ}

/-- An order with the two small primes and no repeated prime. -/
structure FiveAlphabet (k : ℕ) : Prop where
  pos : 0 < k
  least : 5 = k.minFac
  seven : 7 ∣ k
  free : ∀ p m : ℕ, p.Prime → k = p * m → ¬p ∣ m

private theorem prime_gap (rp : r.Prime) (low : 5 ≤ r) :
    r = 5 ∨ r = 7 ∨ 11 ≤ r := by
  have test : ∀ i : Fin 11, 5 ≤ i.val → i.val.Prime → i.val = 5 ∨ i.val = 7 := by decide
  by_contra! h
  have := test ⟨r, h.2.2⟩ low rp
  dsimp only at this
  omega

theorem FiveAlphabet.next (h : FiveAlphabet k) : NextPrime k 5 7 := by
  refine ⟨by decide, h.seven, by decide, ?_⟩
  intro p pp _ hi
  have := prime_gap pp (by omega)
  omega

theorem FiveAlphabet.cost (h : FiveAlphabet k) {X Y : Multiset ℂ}
    (hx : AllLetters k X) (hy : AllLetters k Y) (small : X.card < 5)
    (same : X.sum = Y.sum) (missing : ¬ X ≤ Y) : (5 - X.card) * 6 ≤ Y.card :=
  shortage_bound h.pos h.least (by decide) h.next hx hy small same missing

private theorem lower_order (h : FiveAlphabet (r * m)) (rp : r.Prime) (large : 11 ≤ r) :
    FiveAlphabet m := by
  have md := Nat.dvd_mul_left m r
  have lift (p : ℕ) (pp : p.Prime) (lt : p < r) (pd : p ∣ r * m) : p ∣ m :=
    (pp.dvd_mul.mp pd).resolve_left fun dv => lt.ne ((Nat.prime_dvd_prime_iff_eq pp rp).mp dv)
  have five : 5 ∣ m := lift 5 (by decide) (by omega)
    (by rw [h.least]; exact Nat.minFac_dvd _)
  have pos := (Nat.mul_pos_iff_of_pos_left rp.pos).mp h.pos
  refine ⟨pos, ?_, lift 7 (by decide) (by omega) h.seven, ?_⟩
  · have lo := Nat.le_of_dvd pos five
    have mp := Nat.minFac_prime (by omega : m ≠ 1)
    have low := h.least.trans_le (Nat.minFac_le_of_dvd mp.two_le ((Nat.minFac_dvd m).trans md))
    exact le_antisymm low (Nat.minFac_le_of_dvd (by decide) five)
  intro p a pp form dv
  exact h.free p (r * a) pp (by rw [form, mul_left_comm]) (dvd_mul_of_dvd_right dv r)

/-- Strip the largest prime unless the order is already thirty-five. -/
theorem FiveAlphabet.step (h : FiveAlphabet k) :
    k = 7 * 5 ∨ ∃ r m : ℕ, k = r * m ∧ r.Prime ∧ 11 ≤ r ∧ r.Coprime m ∧ FiveAlphabet m := by
  have lo := Nat.le_of_dvd h.pos h.seven
  have high (p : ℕ) (pp : p.Prime) (pd : p ∣ k) :=
    Nat.le_maxPrimeFac h.pos.ne' pp pd
  have max := high 7 (by decide) h.seven
  have rp := Nat.prime_maxPrimeFac_of_one_lt (by omega : 1 < k)
  by_cases bound : 11 ≤ k.maxPrimeFac
  · obtain ⟨m, eq⟩ := Nat.maxPrimeFac_dvd (n := k)
    exact .inr ⟨_, m, eq, rp, bound, rp.coprime_iff_not_dvd.mpr
      (h.free _ m rp eq), lower_order (by rw [← eq]; exact h) rp bound⟩
  have low : ∀ p : ℕ, p.Prime → p ∣ k → p = 5 ∨ p = 7 := by
    intro p pp pd
    have := high p pp pd
    have := prime_gap pp (h.least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd))
    omega
  obtain ⟨m, eq⟩ := h.seven
  have md : m ∣ k := ⟨7, by rw [eq, mul_comm]⟩
  have fd : 5 ∣ k := by rw [h.least]; exact Nat.minFac_dvd _
  rw [eq] at fd
  have five : 5 ∣ m := (Nat.prime_five.dvd_mul.mp fd).resolve_left (by decide)
  obtain ⟨s, form⟩ := five
  have unique : s = 1 := by
    by_contra other
    have sp := Nat.minFac_prime other
    have sd := Nat.minFac_dvd s
    have div := sd.trans ((Nat.dvd_mul_left s 5).trans (form ▸ md : 5 * s ∣ k))
    rcases low _ sp div with p | p
    · exact h.free 5 (7 * s) (by decide) (by rw [eq, form, mul_left_comm])
        (dvd_mul_of_dvd_right (p ▸ sd) _)
    exact h.free 7 m (by decide) eq (by rw [form]; exact dvd_mul_of_dvd_right (p ▸ sd) _)
  exact .inl (by rw [eq, form, unique, mul_one])

/-- Failure of the threshold at length at most forty forces the two
small primes and a further prime at least eleven. -/
theorem threshold_factors (hk : 0 < k) (lo : 5 ≤ k.minFac)
    (small : n ≤ 40) (fail : ¬ Interval.BelowThreshold k n)
    (free : ∀ p m : ℕ, p.Prime → k = p * m → ¬p ∣ m) :
    FiveAlphabet k ∧ k ≠ 7 * 5 := by
  unfold Interval.BelowThreshold at fail
  push Not at fail
  obtain ⟨a, b, c, ap, bp, cp, ad, bd, cd, ab, bc, bound⟩ := fail
  have al := lo.trans (Nat.minFac_le_of_dvd ap.two_le ad)
  have := prime_gap ap al
  have := prime_gap bp (by omega)
  have := prime_gap cp (by omega)
  have low : b < 11 := by
    by_contra! h
    have := Nat.mul_le_mul al (show 10 ≤ b - 1 by omega)
    omega
  have five : 5 ∣ k := by rwa [show 5 = a by omega]
  have seven : 7 ∣ k := by rwa [show 7 = b by omega]
  refine ⟨⟨hk, le_antisymm lo (Nat.minFac_le_of_dvd (by decide) five), seven, free⟩, ?_⟩
  intro h
  rw [h] at cd
  rcases cp.dvd_mul.mp cd with dv | dv
  · have := Nat.le_of_dvd (by decide : 0 < 7) dv
    omega
  have := Nat.le_of_dvd (by decide : 0 < 5) dv
  omega

end ConductorDescent.SmallNorm
