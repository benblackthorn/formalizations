module

import ConductorDescent.Further.Range.Normalization
public import ConductorDescent.Further.Family.Final
import ConductorDescent.Further.Marked
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.EndpointRows

/-!
# Reduction to a single prime power

The bound on the completed length suffices to split both rows and every
corrected list. The projection keeps the common prime of these cycles.
-/

public section

namespace ConductorDescent

open Boundary Further Further.Range ConductorDescent.Interval

universe u

private theorem increase_alphabet {m k : ℕ} {G : Type u} [Group G] [Fintype G] (dv : m ∣ k)
    (has : (legendrePairs m G).Nonempty) : (legendrePairs k G).Nonempty := by
  obtain ⟨P, a, b, lags⟩ := has
  exact ⟨P, fun x => letter_of_dvd dv (a x), fun x => letter_of_dvd dv (b x), lags⟩

/-- If a pair exists, the completed length and the alphabet order share a unique prime divisor. -/
theorem primary_range_descent :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → 1 < Fintype.card G →
    InPrimaryRange p (Fintype.card G + 1) →
    (legendrePairs k G).Nonempty →
    let H := Fintype.card G + 1
    ∃ r : ℕ, r.Prime ∧ r ∣ H ∧ r ∣ k ∧
      (∀ q : ℕ, q.Prime → q ∣ H → q ∣ k → q = r) ∧
      let h := H / r
      let m := r ^ k.factorization r
      let π := primaryProjection k r
      (∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        r ∣ rowConductor A ∧ r ∣ rowConductor B ∧
        ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
          (phase a A, phase b B) ∈ normalizedPairs k G ∧
          SplitsIntoCycles h r (completedRow (phase a A)) ∧
          SplitsIntoCycles h r (completedRow (phase b B)) ∧
          ∀ t : G, t ≠ 1 →
            SplitsIntoCycles (2 * h) r (correctedList (phase a A) (phase b B) t)) ∧
      (∀ P ∈ normalizedPairs k G, (π ∘ P.1, π ∘ P.2) ∈ normalizedPairs m G) ∧
      ((legendrePairs k G).Nonempty ↔ (legendrePairs m G).Nonempty) := by
  intro k p G _ _ hk least lo size small has H
  obtain ⟨⟨A, B⟩, pair⟩ := has
  obtain ⟨r, rp, rn, rd, a, b, _, _, ph, _⟩ := phase_and_split hk least lo size small pair
  have bound := small.short lo
  have only (q : ℕ) (qp : q.Prime) (qn : q ∣ H) (qd : q ∣ k) : q = r :=
    single_divisor least (by omega : 0 < Fintype.card G + 1) (by omega) rp rd rn qp qd qn
  refine ⟨r, rp, rn, rd, only, ?_⟩
  intro h m π
  have each (U V : G → ℂ) (sol : (U, V) ∈ legendrePairs k G) :
      ∃ u v, IsUniqueNormalizingPhase k U u ∧ IsUniqueNormalizingPhase k V v ∧
        (phase u U, phase v V) ∈ normalizedPairs k G ∧
        Family.Partitions h r (phase u U, phase v V) := by
    obtain ⟨q, qp, qn, qd, rest⟩ := phase_and_split hk least lo size small sol
    rwa [only q qp qn qd] at rest
  have proj (P) (hit : P ∈ normalizedPairs k G) :
      (π ∘ P.1, π ∘ P.2) ∈ normalizedPairs m G := by
    obtain ⟨u, v, hu, hv, _, split⟩ := each P.1 P.2 hit.1
    rw [one_phase hu hit.2.1, one_phase hv hit.2.2] at split
    exact project_pair (by omega : 0 < k) rp rd hit split
  refine ⟨?_, proj, fun _ => ⟨_, (proj _ ph).1⟩, increase_alphabet (Nat.ordProj_dvd k r)⟩
  intro U V sol
  obtain ⟨u, v, hu, hv, norm, parts⟩ := each U V sol
  have pr := least.trans_le (Nat.minFac_le_of_dvd rp.two_le rd)
  have high : 2 < r := by omega
  have hd {W : G → ℂ} {w : ℂ} (hw : IsUniqueNormalizingPhase k W w)
      (s : SplitsIntoCycles h r (completedRow (phase w W))) : r ∣ rowConductor W := by
    rw [rowConductor, ← ratios_phase (letter_ne_zero (by omega : k ≠ 0) hw.1) W]
    exact prime_dvd_conductor high s
  exact ⟨hd hu parts.1, hd hv parts.2.1, u, v, hu, hv, norm, parts⟩

/-- For fixed cycle count the comparison bound gives descent all the way to r. -/
theorem fixed_cycle_existence :
  ∀ (k p r h : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → 1 ≤ h → comparisonBound h < p →
    r.Prime → r ∣ k → 1 < Fintype.card G → Fintype.card G + 1 = h * r →
    InPrimaryRange p (Fintype.card G + 1) →
    ((legendrePairs k G).Nonempty ↔ (legendrePairs r G).Nonempty) := by
  intro k p r h G _ _ hk least lo pos cap rp rd size len small
  refine ⟨fun has => ?_, increase_alphabet rd⟩
  obtain ⟨q, _, _, _, only, each, _⟩ := primary_range_descent k p G hk least lo size small has
  have rn : r ∣ Fintype.card G + 1 := len ▸ dvd_mul_left r h
  have eq := only r rp rn rd
  subst q
  obtain ⟨⟨A, B⟩, pair⟩ := has
  obtain ⟨_, _, u, v, _, _, norm, a, b, lag⟩ := each A B pair
  have count : (Fintype.card G + 1) / r = h := by rw [len, Nat.mul_div_cancel _ rp.pos]
  rw [count] at a b lag
  have odd := odd_of_least least (by omega)
  have result := primary_family_bound k p r h G hk odd least rp rd pos size len
    (phase u A, phase v B) norm a b lag
  have limit : (if h = 4 then 19 else comparisonBound h) < p := by
    split
    next e =>
      rw [e] at cap
      exact lt_of_le_of_lt (by decide : 19 ≤ comparisonBound 4) cap
    exact cap
  obtain ⟨P, sol, _⟩ := result.2.2 limit
  exact ⟨P, sol.1⟩

end ConductorDescent
