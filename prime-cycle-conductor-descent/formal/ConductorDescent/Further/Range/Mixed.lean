module

public import ConductorDescent.Further.Range.Singletons
public import ConductorDescent.Further.Range.Collapse
import ConductorDescent.Further.Range.Counts

/-!
# Agreement between signs

For different signs take powers by the product of the two lengths.
Only these lengths survive the direction count. The length of a
corrected list excludes every cycle of the positive row's length.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

theorem single_divisor {n : ℕ} (least : p = k.minFac) (pos : 0 < n) (short : n < p ^ 2)
    (rp : r.Prime) (rd : r ∣ k) (rn : r ∣ n)
    (qp : q.Prime) (qd : q ∣ k) (qn : q ∣ n) : q = r := by
  by_contra ne
  have cap := Nat.le_of_dvd pos (((Nat.coprime_primes qp rp).mpr ne).mul_dvd_of_dvd_of_dvd qn rn)
  have := Nat.mul_le_mul (Nat.minFac_le_of_dvd qp.two_le qd)
    (Nat.minFac_le_of_dvd rp.two_le rd)
  rw [least, sq] at short
  omega

variable [Fintype G] [Group G]

/-- Information needed for comparing two uniform splittings. -/
structure Lists (k p : ℕ) (A B : G → ℂ) : Prop where
  odd : Odd k
  least : p = k.minFac
  lo : 11 ≤ p
  short : 2 * (Fintype.card G + 1) < p ^ 2
  row : IsRow k A
  other : IsRow k B
  lists : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t))

theorem available (lim : Limits k p A B) (hb : IsRow k B) : Lists k p A B :=
  ⟨lim.odd, lim.least, lim.lo, lim.small.short lim.lo, lim.row, hb, lim.lists⟩

theorem reject_opposites (lim : Lists k p A B) (size : 1 < Fintype.card G)
    (rp : r.Prime) (rd : r ∣ k) (minus : Minus k r A)
    (qp : q.Prime) (qd : q ∣ k) (plus : Plus k q B)
    (len : Fintype.card G + 1 = h * r) (v : Fintype.card G + 1 = j * q + 2)
    (bound : pairs h + pairs j + 3 < p) : False := by
  have pq := lim.least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
  have cop : q.Coprime r := by
    apply (Nat.coprime_primes qp rp).mpr
    intro eq
    have dvd : q ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_left q j)).mpr (by
      rw [← v, len, ← eq]
      exact dvd_mul_left q h)
    have := Nat.le_of_dvd (by decide) dvd
    have := lim.lo
    omega
  have short := lim.short
  refine no_collapse lim.odd.pos lim.least lim.lo pq qp cop size (by omega)
    lim.row lim.other plus ?_
  obtain ⟨S, cs, ls⟩ := minus.labels rp (dvd_mul_right r q) len
  obtain ⟨T, o, ho, ct, lt, _⟩ := plus.labels qp (dvd_mul_left q r) (h := j) (by omega)
  intro t ne
  have few : (powerImage (r * q) (rowBag (correctedList A B t))).card < p := by
    have le := image_card (r * q) (fixed S T) (rowBag (correctedList A B t))
    have outside := two_outside lim.odd.pos.ne' lim.other fixed_one
      (right_ratios (S := S)) ho lt t
    rw [outside_lag _ fixed_one, no_outside lim.odd.pos.ne' lim.row fixed_one left_ratios ls] at le
    have := fixed_card cs ct
    omega
  refine no_second lim.least rp rd (alone_product lim.odd.pos.ne' lim.least qp rp few)
    (lim.lists t ne) ?_ ?_
  · rw [corrected_length]
    exact dvd_mul_of_dvd_right minus.length _
  rwa [corrected_length]

theorem different_signs (lim : Limits k p A B) (hb : IsRow k B) (size : 1 < Fintype.card G)
    (rp : r.Prime) (rd : r ∣ k) (minus : Minus k r A)
    (qp : q.Prime) (qd : q ∣ k) (plus : Plus k q B) : False := by
  have pr := lim.least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)
  have pq := lim.least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
  obtain ⟨h, len⟩ := minus.length
  obtain ⟨j, pos⟩ := plus.length
  rw [mul_comm] at len pos
  have v : Fintype.card G + 1 = j * q + 2 := by omega
  exact reject_opposites (available lim hb) size rp rd minus qp qd plus len v
    (mixed_count lim.lo lim.small pr pq len v)

theorem negative_lists (lim : Lists k p A B) (rp : r.Prime) (rd : r ∣ k)
    (minus : Minus k r A) (other : Minus k r B)
    (len : Fintype.card G + 1 = h * r) (cap : 2 * pairs h + 1 ≤ 2 * p)
    (t : G) (ne : t ≠ 1) : Uniform k r (rowBag (correctedList A B t)) := by
  obtain ⟨S, cs, ls⟩ := minus.labels rp (dvd_refl r) len
  obtain ⟨T, ct, lt⟩ := other.labels rp (dvd_refl r) len
  have few : (powerImage r (rowBag (correctedList A B t))).card ≤ 2 * p := by
    have le := image_card r (fixed S T) (rowBag (correctedList A B t))
    rw [outside_lag _ fixed_one, no_outside lim.odd.pos.ne' lim.row fixed_one left_ratios ls,
      no_outside lim.odd.pos.ne' lim.other fixed_one right_ratios lt] at le
    have := fixed_card cs ct
    omega
  refine no_second lim.least rp rd (alone_power lim.odd lim.least rp few) (lim.lists t ne) ?_ ?_
  · rw [corrected_length]
    exact dvd_mul_of_dvd_right minus.length _
  rw [corrected_length]
  exact lim.short

theorem negative_lags (lim : Limits k p A B) (hb : IsRow k B) (rp : r.Prime)
    (rd : r ∣ k) (minus : Minus k r A) (other : Minus k r B) (t : G) (ne : t ≠ 1) :
    Uniform k r (rowBag (correctedList A B t)) := by
  obtain ⟨h, len⟩ := minus.length
  rw [mul_comm] at len
  have pr := lim.least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)
  have cap := pairs_cap lim.lo lim.small ((Nat.mul_le_mul_left h pr).trans len.ge)
  exact negative_lists (available lim hb) rp rd minus other len (by omega) t ne

end ConductorDescent.Further.Range
