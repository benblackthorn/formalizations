module

public import ConductorDescent.Interval.Upper.OddCounts

/-!
# A second prime length for two positive rows

Below the endpoint a corrected list has at most six cycles. With
three blocks of length r in each row it has 6r + 4 terms, so the
second length must exceed r.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

theorem six_limit {i : ℕ} (pr : p ≤ r) (pq : p ≤ q)
    (ro : Odd r) (qo : Odd q)
    (hi : h < 4 * p) (len : 2 * h = i * r + j * q) : i + j ≤ 6 := by
  have low : (i + j) * p ≤ 2 * h := by
    rw [len, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left i pr) (Nat.mul_le_mul_left j pq)
  have lt : i + j < 8 := by
    by_contra! bad
    have := Nat.mul_le_mul_right p bad
    omega
  have er := Nat.odd_iff.mp ro
  have eq := Nat.odd_iff.mp qo
  have par := congrArg (· % 2) len
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod i, Nat.mul_mod j, er, eq, mul_one,
    mul_one, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod] at par
  omega

theorem split_positive (b : Bounds k p G) (rp : r.Prime) (rd : r ∣ k)
    (cyc : Cycles k X) (len : X.card = 2 * (h * r + 2))
    (hi : h * r + 2 < 4 * p) (few : (powerImage r X).card ≤ 17) :
    ∃ q Y Z i j, Nat.Prime q ∧ q ∣ k ∧ 0 < j ∧ i + j ≤ 6 ∧
      q ≤ (powerImage r X).card ∧ X = Y + Z ∧ Uniform k r Y ∧ Uniform k q Z ∧
      Y.card = i * r ∧ Z.card = j * q ∧ 2 * (h * r + 2) = i * r + j * q := by
  have pr := b.low rp rd
  have lo := b.lo
  rcases two_parts (alone_power b.odd b.least rp (by omega)) cyc with only |
    ⟨q, Y, Z, qp, qd, diff, eq, left, right, pos⟩
  · have dv := only.divides
    rw [len, Nat.mul_add] at dv
    have := Nat.le_of_dvd (by decide : 0 < 2 * 2)
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_left r h) 2)).mpr dv)
    omega
  obtain ⟨i, yi⟩ := left.divides
  obtain ⟨j, zj⟩ := right.divides
  rw [mul_comm] at yi zj
  have jp := Nat.pos_of_mul_pos_right (zj ▸ pos : 0 < j * q)
  have length := len.symm
  rw [eq, Multiset.card_add, yi, zj] at length
  have cap := six_limit pr (b.low qp qd) (b.odd.of_dvd_nat rd) (b.odd.of_dvd_nat qd) hi length
  refine ⟨q, Y, Z, i, j, qp, qd, jp, cap, ?_, eq, left, right, yi, zj, length⟩
  cases right with
  | nil => simp at pos
  | cons t c _ _ hc same _ =>
    subst t
    have sub : cycleBag q c ≤ X := by rw [eq]; exact le_self_add.trans le_add_self
    have cost := Finset.card_le_card (powers_mono r sub)
    rwa [survives b.hk.ne_zero qp (fun dv => diff ((Nat.prime_dvd_prime_iff_eq qp rp).mp dv))
      hc] at cost

end ConductorDescent.Interval.Upper
