module

public import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.ListCycles

/-!
# Only the least prime occurs in a corrected endpoint lag

Two different larger primes need too many directions after taking
pth powers. A single larger prime would occur a multiple of p times,
exceeding the full length of the lag.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset

variable {k p q r : ℕ} {X Y : Multiset ℂ}

private theorem one_outside (ko : Odd k) (pp : p.Prime)
    (least : p = k.minFac) (lo : 11 ≤ p) (few : (powerImage p X).card ≤ 25)
    (qp : q.Prime) (qd : q ∣ k) (nq : q ≠ p)
    (rp : r.Prime) (rd : r ∣ k) (nr : r ≠ p)
    {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (sa : cycleBag q a ≤ X) (sb : cycleBag r b ≤ X) : q = r := by
  by_contra diff
  have all (z) (hz : z ∈ X) : z ^ p ∈ powerImage p X :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)
  obtain ⟨A, l, ca, pa⟩ := cycle_image pp ko.pos.ne' ha qp nq sa all
  obtain ⟨B, s, cb, pb⟩ := cycle_image pp ko.pos.ne' hb rp nr sb all
  have meet : (A ∩ B).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨u, v⟩ := mem_inter.mp hx
    obtain ⟨w, z⟩ := mem_inter.mp hy
    exact equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos
      ((pa _ u).trans (pa _ w).symm) ((pb _ v).trans (pb _ z).symm)
  have low := Nat.minFac_le_of_dvd qp.two_le qd
  have high := Nat.minFac_le_of_dvd rp.two_le rd
  obtain ⟨i, hi⟩ := ko.of_dvd_nat qd
  obtain ⟨j, hj⟩ := ko.of_dvd_nat rd
  have cap := (card_le_card (union_subset l s)).trans few
  have := card_union_add_card_inter A B
  omega

private theorem two_lengths (cyc : Cycles k Y)
    (only : ∀ r : ℕ, r.Prime → r ∣ k → ∀ a ∈ roots k, cycleBag r a ≤ Y → r = p ∨ r = q) :
    ∃ i j : ℕ, Y.card = i * p + j * q := by
  induction cyc with
  | nil => exact ⟨0, 0, by simp⟩
  | @cons r a rp rd ha Z _ ih =>
    obtain ⟨i, j, eq⟩ := ih (fun s sp sd b hb sub => only s sp sd b hb (sub.trans le_add_self))
    rw [Multiset.card_add, card_cycleBag, eq]
    rcases only r rp rd a ha le_self_add with rfl | rfl
    · exact ⟨i + 1, j, by ring⟩
    · exact ⟨i, j + 1, by ring⟩

theorem only_endpoint_prime (ko : Odd k) (pp : p.Prime)
    (least : p = k.minFac) (lo : 11 ≤ p) (few : (powerImage p X).card ≤ 25)
    (letters : AllLetters k X) (zero : X.sum = 0) (size : X.card = 8 * p)
    (qp : q.Prime) (qd : q ∣ k) {a : ℂ} (ha : a ∈ roots k) (sub : cycleBag q a ≤ X) :
    q = p := by
  by_contra nq
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  have yx : Y ≤ X := by rw [eq]; exact le_add_self
  have len : q + Y.card = 8 * p := by simpa only [eq, Multiset.card_add, card_cycleBag] using size
  have van : Y.sum = 0 := by rw [eq, Multiset.sum_add, cycle_sum qp, zero_add] at zero; exact zero
  have cyc : Cycles k Y := cycles_below_threshold ko.pos
    (fun z hz => letters _ (Multiset.mem_of_le yx hz))
    (below_threshold ko least (.inr (.inr ⟨by omega, by omega⟩))) van
  obtain ⟨i, j, split⟩ := two_lengths (p := p) (q := q) cyc (by
    intro r rp rd b hb part
    by_cases same : r = p
    · exact .inl same
    exact .inr (one_outside ko pp least lo few qp qd nq rp rd same ha hb sub (part.trans yx)).symm)
  have full : (j + 1) * q + i * p = 8 * p := by rw [Nat.succ_mul]; omega
  have dv : p ∣ (j + 1) * q := (Nat.dvd_add_iff_left (Nat.dvd_mul_left p i)).mpr
    (full ▸ Nat.dvd_mul_left p 8)
  have cop := (Nat.coprime_primes pp qp).mpr (Ne.symm nq)
  have many := Nat.le_of_dvd (Nat.succ_pos j) (cop.dvd_of_dvd_mul_right dv)
  have low := Nat.minFac_le_of_dvd qp.two_le qd
  have limit : p * 9 ≤ (j + 1) * q := Nat.mul_le_mul many (by omega)
  omega

end ConductorDescent.Interval
