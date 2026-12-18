module

public import ConductorDescent.Interval.EndpointDirections
import ConductorDescent.Interval.EndpointOutside
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.Test

/-!
# The uniform splitting at the four-cycle endpoint

For a normalized pair over an alphabet with least prime at least
eleven, both completed rows have four cycles of the least prime
length. Each corrected lag has eight. All partitions are partitions
of occurrences, including the two corrections.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p : ℕ} {I G : Type u} [Fintype I] [Group G] [Fintype G]

theorem realize_four (hk : k ≠ 0) (pp : p.Prime) {A : I → ℂ}
    (four : FourCycles k p (rowBag A)) : SplitsIntoCycles 4 p A := by
  obtain ⟨_, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, eq⟩ := four
  refine realize_cycles pp.pos ![a, b, c, d] ?_ ?_
  · intro i
    apply Complex.norm_eq_one_of_pow_eq_one _ hk
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [eq, add_assoc]
    rfl

private theorem realize_eight (ko : Odd k) (pp : p.Prime)
    (least : p = k.minFac) (lo : 11 ≤ p) {A : I → ℂ}
    (cyc : Cycles k (rowBag A)) (letters : IsRow k A) (zero : rowSum A = 0)
    (size : (rowBag A).card = 8 * p) (few : (powerImage p (rowBag A)).card ≤ 25) :
    SplitsIntoCycles 8 p A := by
  obtain ⟨i, count, f, row, eq⟩ := homogeneous (p := p) cyc
    (fun _ qp qd _ ha sub => only_endpoint_prime ko pp least lo few
      (letters_rowBag _ letters) zero size qp qd ha sub)
  obtain rfl := Nat.eq_of_mul_eq_mul_right pp.pos (count.symm.trans size)
  exact realize_cycles pp.pos f (fun i => Complex.norm_eq_one_of_pow_eq_one (row i) ko.pos.ne') eq

/-- Every normalized pair at the endpoint has the required partitions,
prior to identifying whether the pair belongs to a circle. -/
theorem endpoint_cycles (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) {P : (G → ℂ) × (G → ℂ)}
    (pair : P ∈ normalizedPairs k G) :
    SplitsIntoCycles 4 p (completedRow P.1) ∧ SplitsIntoCycles 4 p (completedRow P.2) ∧
      ∀ t : G, t ≠ 1 → SplitsIntoCycles 8 p (correctedList P.1 P.2 t) := by
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have ko := odd_of_least least (by omega)
  have l := endpoint_row hk least lo n pair.1 pair.2.1
  have r := endpoint_row hk least lo n (swap_pair pair.1) pair.2.2
  refine ⟨realize_four hk.ne_zero pp l, realize_four hk.ne_zero pp r, fun t ne => ?_⟩
  have cyc := corrected_cycles ko least (.inr (.inr ⟨by omega, n.le⟩)) pair.1 ne
  have few := few_directions hk.ne_zero pp pair.1.1 pair.1.2.1 l r t
  exact realize_eight ko pp least lo cyc (corrected_row (P := P) pair.1.1 pair.1.2.1 t)
    (corrected_zero pair.1 ne) (by rw [corrected_length]; omega) few

end ConductorDescent.Interval
