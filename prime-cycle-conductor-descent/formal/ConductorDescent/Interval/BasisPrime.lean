module

public import ConductorDescent.Interval.BasisCompress

/-!
# A single prime for a rank obstruction

Any common prime factor of the determinant and alphabet is at least
eleven. The remaining cofactor is at most two, hence invertible on
the labels.
-/

public section

namespace ConductorDescent.Interval.Basis

universe u v

open Boundary Finset Labels Motion Matrix
open scoped Classical

variable {k p : ℕ} {x : Fin 3 → Label k} {f : Place → Label k}

theorem Cover.prime (h : Cover x f) (lo : 11 ≤ k.minFac) (nz : ∀ i, x i ≠ 0)
    (lift : ∀ i, ∃ t, p • t = x i) (bad : ¬ Spanned p f) :
    ∃ q, Nat.Prime q ∧ k.minFac ≤ q ∧ q ≤ 31 ∧ ∀ i, q • x i = 0 := by
  obtain ⟨d, pos, bound, nc, hit⟩ := h.obstruction lo nz lift bad
  obtain ⟨q, qp, dv, dk⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have least := Nat.minFac_le_of_dvd qp.two_le dk
  refine ⟨q, qp, least, (Nat.le_of_dvd pos dv).trans bound, fun i => ?_⟩
  obtain ⟨m, rfl⟩ := dv
  have ne : m ≠ 0 := (Nat.pos_of_mul_pos_left pos).ne'
  have lt : m < k.minFac := by
    by_contra! high
    have := Nat.mul_le_mul (lo.trans least) (lo.trans high)
    omega
  apply small_multiple ne lt
  rw [← mul_smul, mul_comm]
  exact hit i

end ConductorDescent.Interval.Basis
