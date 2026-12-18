module

public import ConductorDescent.Interval.Upper.PositiveSplit

/-!
# At most seventeen product labels per lag from two positive triples

The two singletons add at most four terms at a lag. The
additional prime is larger than the block length, so both
positive signs can only arise at small primes.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

variable [Group G]

theorem positive_power_bound (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (rp : r.Prime) (plus : Plus k r A) (other : Plus k r B)
    (len : Fintype.card G = h * r + 1) (t : G) :
    (powerImage r (rowBag (correctedList A B t))).card ≤ 2 * pairs h + 5 := by
  obtain ⟨S, o, ho, cs, ls, _⟩ := plus.labels rp (dvd_refl r) len
  obtain ⟨T, e, he, ct, lt, _⟩ := other.labels rp (dvd_refl r) len
  have left := two_outside (A := A) b.hk.ne_zero pair.1 fixed_one (left_ratios (T := T)) ho ls t
  have right := two_outside (A := B) b.hk.ne_zero pair.2.1 fixed_one (right_ratios (S := S)) he lt t
  have cap := fixed_card cs ct
  have le := image_card r (fixed S T) (rowBag (correctedList A B t))
  rw [outside_lag _ fixed_one] at le
  omega

theorem positive_bounds (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1))
    (rp : r.Prime) (rd : r ∣ k) (plus : Plus k r A) (other : Plus k r B) :
    Fintype.card G = 3 * r + 1 ∧ r < 17 := by
  obtain ⟨i, hi, len⟩ := positive_count b odd rp rd plus
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp b.size
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have few := positive_power_bound b pair rp plus other len t
  have cap : pairs i ≤ 6 := pairs_mono (show i ≤ 3 by omega)
  have strict := strict_length b odd
  have size : (rowBag (correctedList A B t)).card = 2 * (i * r + 2) := by
    rw [corrected_length, len, Nat.add_assoc]
  obtain ⟨q, _, _, u, v, qp, qd, _, cut, low, _, _, _, _, _, total⟩ :=
    split_positive b rp rd (b.lists pair t ne) size (by omega) (by omega)
  have := b.low qp qd
  have lo := b.lo
  rcases hi with rfl | rfl
  · change _ ≤ 2 * 0 + 5 at few
    omega
  have large : r < q := by
    by_contra! bad
    have lim := (Nat.add_le_add_left (Nat.mul_le_mul_left v bad) (u * r))
    rw [← Nat.add_mul] at lim
    have := lim.trans (Nat.mul_le_mul_right r cut)
    omega
  exact ⟨len, by omega⟩

end ConductorDescent.Interval.Upper
