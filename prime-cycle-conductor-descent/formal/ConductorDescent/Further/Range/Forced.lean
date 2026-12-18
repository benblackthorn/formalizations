module

import ConductorDescent.Further.Range.FourEdges
public import ConductorDescent.Further.Range.Cover
import ConductorDescent.Further.Range.Separate

/-!
# Consequences of the four singleton products at a single lag

The exceptional length cannot be absent, since a prime at least
eleven does not divide four. Equality puts the fixed set and all
`r`th powers of the products in a single group of prime order.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

theorem positive_lag (ko : Odd k) (least : p = k.minFac) (lo : 11 ≤ p)
    (pp : p.Prime) (rp : r.Prime) (rd : r ∣ k)
    (small : InPrimaryRange p (h * r + 2)) (one : (1 : ℂ) ∈ F)
    (bound : F.card ≤ 2 * pairs h + 1)
    (cyc : Cycles k X) (len : X.card = 2 * (h * r + 2)) (fee : outside r F X ≤ 4) :
    r = p ∧ F.card = p ∧ 2 * pairs h + 1 = p ∧ 5 ≤ h ∧ outside r F X = 4 ∧
      ∃ q, Nat.Prime q ∧ q ≤ p + 4 ∧ (∀ z ∈ F, z ∈ roots q) ∧ ∀ z ∈ X, z ^ r ∈ roots q := by
  have pr := least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)
  have cap := pairs_cap lo small ((Nat.mul_le_mul_left h pr).trans (Nat.le_add_right _ _))
  have few : (powerImage r X).card ≤ 2 * p := by
    have := image_card r F X
    omega
  rcases two_parts (alone_power ko least rp few) cyc with left |
    ⟨q, Y, Z, qp, qd, diff, rfl, left, right, pos⟩
  · obtain ⟨i, eq⟩ := left.divides
    rw [mul_comm] at eq
    have bad := residue (show 11 ≤ r by omega) (i := i) (j := 0) (q := 0) (h := h)
      (by rw [← eq, len, zero_mul, add_zero])
    simp at bad
  obtain ⟨i, iy⟩ := left.divides
  obtain ⟨j, jz⟩ := right.divides
  rw [mul_comm] at iy jz
  rw [Multiset.card_add, iy, jz] at len
  rw [outside_add] at fee ⊢
  have zero := no_room rp left (F := F) (by omega)
  have jp : 0 < j := Nat.pos_of_mul_pos_right (jz ▸ pos : 0 < j * q)
  have pq := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
  have cover := cover_all ko.pos.ne' qp
    (fun dv => diff ((Nat.prime_dvd_prime_iff_eq qp rp).mp dv)) one (by omega) right jz
  have cost := cover.1.trans (show outside r F Z ≤ 4 by omega)
  have rem := residue (show 11 ≤ r by omega) len.symm
  have po := ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k)
  obtain rfl := must_be_least lo pr pq po (ko.of_dvd_nat rd) small bound jp rem cost
  obtain ⟨full, tight, upper⟩ := four_needed lo (show r < q by omega) (by omega) jp rem cost
  have eq : 2 * pairs h + 1 = r := by omega
  have height := many_blocks pp lo small eq
  rw [full] at cover
  obtain ⟨fixed, coverZ⟩ := cover.2 (by omega)
  refine ⟨rfl, full, eq, height, by omega, q, qp, upper, fixed jp, ?_⟩
  exact fun z hz => (Multiset.mem_add.mp hz).elim
    (fun hy => fixed jp _ (zero.2 z hy)) (coverZ z)


end ConductorDescent.Further.Range
