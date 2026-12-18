module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.PrimeComparison

/-!
# The length bound for splitting a vanishing sum

The comparison uses the three primes present at a single splitting
step. A repeated prime separates its slices without any size test.
A squarefree alphabet with one or two primes also needs no size test.
-/

public section

namespace ConductorDescent.Interval

open Boundary Finset

/-- Strictly below the three-prime bound for every ordered triple of prime
divisors. With fewer than three distinct primes this holds at every length. -/
@[expose]
def BelowThreshold (k n : ℕ) : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ∣ k → q ∣ k → r ∣ k →
    p < q → q < r → n < p * (q - 1) + (r - q)

variable {k m n p q r : ℕ}

/-- A shorter list over a subgroup satisfies the same test. -/
theorem BelowThreshold.restrict {j : ℕ} (h : BelowThreshold k n) (dv : m ∣ k) (le : j ≤ n) :
    BelowThreshold m j :=
  fun a b c ap bp cp ad bd cd ab bc =>
    le.trans_lt (h a b c ap bp cp (ad.trans dv) (bd.trans dv) (cd.trans dv) ab bc)

/-- A missing letter in a slice of length s costs at least the full
three-prime bound once the other slices have been counted. -/
private theorem shortage_cost {s : ℕ} (hs : 1 ≤ s) (small : s ≤ p) (pq : p < q) (qr : q < r) :
    p * (q - 1) + (r - q) ≤ (r - 1) * s + (p - s) * (q - 1) := by
  calc
    _ ≤ p * (q - 1) + (r - q) * s := by
      gcongr
      exact Nat.le_mul_of_pos_right _ hs
    _ = (s + (p - s)) * (q - 1) + (r - q) * s := by rw [Nat.add_sub_of_le small]
    _ = _ := by rw [show r - 1 = (r - q) + (q - 1) by omega]; ring

/-- In the composite squarefree case the shortest slice is small enough
for the shortage estimate. -/
private theorem shortest_included (rp : r.Prime) (pos : 0 < m)
    (least : p = m.minFac) (pp : p.Prime) (middle : NextPrime m p q)
    (lt : ∀ b : ℕ, b.Prime → b ∣ m → b < r)
    (Y : Fin r → Multiset ℂ) (letters : ∀ i, AllLetters m (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (bound : BelowThreshold (r * m) (∑ i, (Y i).card))
    (u : Fin r) (short : ∀ i, (Y u).card ≤ (Y i).card) : ∀ i, Y u ≤ Y i := by
  by_cases nil : Y u = 0
  · simp [nil]
  have s1 := Multiset.card_pos.mpr nil
  have pd : p ∣ m := least ▸ Nat.minFac_dvd m
  have pq := middle.lt
  have qr := lt q middle.prime middle.dvd
  have md := Nat.dvd_mul_left m r
  have cap := bound p q r pp middle.prime rp (pd.trans md) (middle.dvd.trans md)
    (Nat.dvd_mul_right r m) pq qr
  have sp : (Y u).card < p := by
    have low : r * (Y u).card ≤ ∑ i, (Y i).card := by
      simpa using sum_le_sum (s := univ) (f := fun _ : Fin r => (Y u).card) (fun i _ => short i)
    by_contra! high
    apply cap.not_ge
    calc
      _ ≤ p * (q - 1) + p * (r - q) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pp.pos) _
      _ ≤ p * r := by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_comm]; exact (Nat.mul_le_mul_left r high).trans low
  intro i
  by_contra missing
  have cost := shortage_bound pos least pp middle (letters u) (letters i) sp (same u i) missing
  exact cap.not_ge ((shortage_cost s1 sp.le pq qr).trans
    ((Nat.add_le_add_left cost _).trans (mass_except Y u i short)))

/-- When the cofactor has no repeated prime and is composite, find the
second prime by dividing out its least prime. -/
private theorem middle_exists (lt : 1 < m) (composite : ¬ m.Prime)
    (squarefree : ∀ a b : ℕ, a.Prime → m = a * b → ¬ a ∣ b) :
    ∃ q, NextPrime m m.minFac q := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime lt.ne'
  obtain ⟨b, eq⟩ : p ∣ m := Nat.minFac_dvd m
  have b1 : b ≠ 1 := by
    intro e
    rw [e, mul_one] at eq
    exact composite (eq.symm ▸ pp)
  have qp := Nat.minFac_prime b1
  have qd : b.minFac ∣ m := eq.symm ▸ (Nat.minFac_dvd b).trans (Nat.dvd_mul_left b p)
  have ne : p ≠ b.minFac := fun e => squarefree p b pp eq (e.symm ▸ Nat.minFac_dvd b)
  refine ⟨b.minFac, qp, qd, lt_of_le_of_ne (Nat.minFac_le_of_dvd qp.two_le qd) ne, ?_⟩
  intro s sp sd ps
  rw [eq] at sd
  rcases sp.dvd_mul.mp sd with d | d
  · exact (ps.ne ((Nat.prime_dvd_prime_iff_eq sp pp).mp d).symm).elim
  · exact Nat.minFac_le_of_dvd sp.two_le d

/-- The shortest slice is common to all slices of a squarefree alphabet
below the bound, including the unrestricted two-prime case. -/
theorem common_slice (rp : r.Prime) (pos : 0 < m)
    (squarefree : ∀ a b : ℕ, a.Prime → m = a * b → ¬ a ∣ b)
    (lt : ∀ b : ℕ, b.Prime → b ∣ m → b < r)
    (Y : Fin r → Multiset ℂ) (letters : ∀ i, AllLetters m (Y i))
    (same : ∀ i j, (Y i).sum = (Y j).sum)
    (bound : BelowThreshold (r * m) (∑ i, (Y i).card)) : ∃ u, ∀ i, Y u ≤ Y i := by
  have hr : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, rp.pos⟩, mem_univ _⟩
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun i : Fin r => (Y i).card) hr
  have short (i) := hu i (mem_univ i)
  refine ⟨u, ?_⟩
  by_cases one : m = 1
  · have all (i) : AllLetters 2 (Y i) :=
      fun z hz => letter_of_dvd (by rw [one]; exact one_dvd _) (letters i z hz)
    exact fun i => prime_containment Nat.prime_two (all u) (all i) (short i) (same u i)
  by_cases mp : m.Prime
  · exact fun i => prime_containment mp (letters u) (letters i) (short i) (same u i)
  obtain ⟨q, middle⟩ := middle_exists (by omega) mp squarefree
  exact shortest_included rp pos rfl (Nat.minFac_prime one) middle lt Y letters same bound u short

end ConductorDescent.Interval
