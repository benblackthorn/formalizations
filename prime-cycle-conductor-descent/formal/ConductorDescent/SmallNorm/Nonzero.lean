module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Boundary.Energy
import ConductorDescent.SmallNorm.SmallAlphabet

/-!
# Nonvanishing of row sums for least prime at least eleven

A zero sum leaves the full energy two to the other row. The latter must
use a nontrivial divisor of 105 after removal of a phase.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- If one sum is zero, the other is a cyclotomic integer of squared modulus two. -/
theorem partner (hk : 0 < k) (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    rowSum B ∈ AddSubgroup.closure (roots k) ∧ rowSum B * star (rowSum B) = 2 := by
  refine ⟨AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure (pair.2.1 i)), ?_⟩
  have eq : ‖rowSum A‖ ^ 2 + ‖rowSum B‖ ^ 2 = 2 :=
    energy_embeddings hk A B pair.1 pair.2.1 (RingHom.id ℂ) pair.2.2 (RingHom.id ℂ)
  rw [zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at eq
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, eq, Complex.ofReal_ofNat]

/-- No row sum vanishes when every prime of the alphabet is at least eleven. -/
theorem nonzero (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨hz, two⟩ := partner (lt_trans Nat.zero_lt_one hk) pair zero
  have high (r : ℕ) (hr : 2 ≤ r) (dv : r ∣ k) : 11 ≤ r :=
    lo.trans (least.trans_le (Nat.minFac_le_of_dvd hr dv))
  have odd : Odd k := Nat.not_even_iff_odd.mp fun e =>
    (by decide : ¬11 ≤ 2) (high 2 le_rfl (even_iff_two_dvd.mp e))
  obtain ⟨n, hn, small, dv, _⟩ := reduce_alphabet odd hz two
  have min := Nat.minFac_prime hn.ne'
  have rd := Nat.minFac_dvd n
  have large := high _ min.two_le (rd.trans dv)
  have factors : n.minFac ∣ 3 * 5 * 7 := rd.trans small
  rcases min.dvd_mul.mp factors with left | right
  · rcases min.dvd_mul.mp left with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  have := Nat.le_of_dvd (by decide : 0 < 7) right
  omega

end ConductorDescent.SmallNorm
