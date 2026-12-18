module

public import ConductorDescent.Interval.Upper.WideGap
import ConductorDescent.Interval.Upper.UniformRows

/-!
# One or three blocks for a uniform row at odd completed length
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

theorem one_or_three {m : ℕ} (b : Bounds k p G) (rd : r ∣ k) (rp : r.Prime)
    (odd : Odd m) (short : m < 4 * p) (len : m = h * r) : h = 1 ∨ h = 3 := by
  have low := b.low rp rd
  have few : h < 4 := by
    by_contra! large
    have := Nat.mul_le_mul large low
    omega
  obtain ⟨i, hi⟩ := odd
  rcases show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega with rfl | rfl | rfl | rfl <;> omega

theorem positive_count (b : Bounds k p G) (odd : Odd (Fintype.card G + 1))
    (rp : r.Prime) (rd : r ∣ k) (pos : Plus k r A) :
    ∃ h, (h = 1 ∨ h = 3) ∧ Fintype.card G = h * r + 1 := by
  obtain ⟨h, len⟩ := pos.length
  rw [mul_comm] at len
  obtain ⟨i, hi⟩ := odd
  have size := b.size
  have cap := b.hi
  exact ⟨h, one_or_three (m := Fintype.card G - 1) b rd rp ⟨i - 1, by omega⟩
    (by omega) len, by omega⟩

variable [Group G]

theorem odd_mixed (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1))
    (rp : r.Prime) (rd : r ∣ k) (minus : Minus k r A)
    (qp : q.Prime) (qd : q ∣ k) (plus : Plus k q B) : False := by
  obtain ⟨h, len⟩ := minus.length
  rw [mul_comm] at len
  have few := one_or_three b rd rp odd (strict_length b odd) len
  obtain ⟨j, small, v⟩ := positive_count b odd qp qd plus
  refine reject_opposites (j := j) (lists_of b pair) b.size rp rd minus qp qd plus len
    (by omega) ?_
  have lo := b.lo
  rcases few with rfl | rfl <;> rcases small with rfl | rfl <;> unfold pairs <;> omega

end ConductorDescent.Interval.Upper
