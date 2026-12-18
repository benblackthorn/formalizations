module

public import ConductorDescent.Statements.ShortSums
import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Trace

/-!
# Traces and deficiency

The least prime bounds the negative traces. A positive trace at a
nonidentity letter requires two distinct prime factors in its order.
-/

public section

namespace ConductorDescent

open Boundary

/-- Exact normalized traces and bounds away from one, including prime powers. -/
theorem trace_bounds :
  ∀ (k p : ℕ) [NeZero k], 1 < k → Odd k → p = k.minFac → ∀ z ∈ roots k,
    (∀ d : ℕ, d ∣ k → IsPrimitiveRoot z d →
      normalizedTrace k z = (ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ)) ∧
    (z ≠ 1 →
      -1 / ((p - 1 : ℕ) : ℝ) ≤ (normalizedTrace k z).re ∧
      (∀ q, NextFactor k p q →
        (normalizedTrace k z).re ≤ 1 / (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ))) ∧
      ((¬ ∃ q, NextFactor k p q) → (normalizedTrace k z).re ≤ 0)) := by
  classical
  intro k p _ hk _ least z hz
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have low : ∀ r : ℕ, r.Prime → r ∣ k → p ≤ r :=
    fun _ pr dv => least ▸ Nat.minFac_le_of_dvd pr.two_le dv
  have eq : normalizedTrace k z = rootUnitMean k z := rfl
  rw [eq]
  constructor
  · intro d dk prim
    let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos dk (by omega)).ne'⟩
    exact root_unit_mean_eq dk prim
  intro ne
  refine ⟨root_unit_mean_re_lower hz ne pp.one_lt low, ?_, ?_⟩
  · intro q hq
    exact root_unit_mean_re_upper hz ne pp.one_lt hq.1.one_lt low
      fun r s pr ps rd sd lt => hq.2.2.2 s ps sd (lt_of_le_of_lt (low r pr rd) lt)
  intro none
  have only (r : ℕ) (pr : r.Prime) (rd : r ∣ k) : r = p := by
    refine le_antisymm ?_ (low r pr rd)
    by_contra! lt
    have h : ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ p < q := ⟨r, pr, rd, lt⟩
    obtain ⟨qp, qk, pq⟩ := Nat.find_spec h
    exact none ⟨Nat.find h, qp, qk, pq, fun _ rp rk hr => Nat.find_min' h ⟨rp, rk, hr⟩⟩
  exact root_unit_mean_re_nonpos hz ne fun r s pr ps rd sd =>
    (only r pr rd).trans (only s ps sd).symm

/-- For equal sums with `X.card < p`, a deficiency in `Y` forces a second prime
and a lower bound on the length of `Y`. -/
theorem missing_letter :
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → ∀ X Y : Multiset ℂ,
    (∀ z ∈ X, z ∈ roots k) → (∀ z ∈ Y, z ∈ roots k) →
    X.sum = Y.sum → X.card < p → ¬ X ≤ Y →
    ∃ q, NextFactor k p q ∧ (p - X.card) * (q - 1) ≤ Y.card := by
  intro k p hk _ least X Y hx hy eq size miss
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  by_contra no
  apply miss
  apply contain_if_small (by omega) least pp X Y hx hy size eq
  intro q h
  exact lt_of_not_ge fun large => no ⟨q, ⟨h.prime, h.dvd, h.lt, h.least⟩, large⟩

end ConductorDescent
