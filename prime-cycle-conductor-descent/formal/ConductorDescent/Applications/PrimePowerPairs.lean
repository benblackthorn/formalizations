module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Applications.PrimePowerPrincipals
import ConductorDescent.Boundary.Energy

/-!
# Normalizing pairs over prime-power alphabets

When the completed length is divisible by the prime, each row has a unique
normalizing phase in the original alphabet. The two phases preserve the
equations at every lag.
-/

public section

namespace ConductorDescent

open Boundary

variable {G : Type*} [Fintype G]

private theorem inverse_normalizes {k : ℕ} (hk : k ≠ 0) {W : G → ℂ}
    {a : ℂ} (ha : a ∈ roots k) (hs : rowSum W = -a) :
    IsUniqueNormalizingPhase k W a⁻¹ := by
  have hw : rowSum (phase a⁻¹ W) = -1 := by
    rw [rowSum_phase, hs, mul_neg, inv_mul_cancel₀ (letter_ne_zero hk ha)]
  exact ⟨(invPhase ⟨a, ha⟩).2, hw, fun _ _ h => phase_unique W h hw⟩

/-- At a prime power, when the completed length is divisible by the prime,
the two unique normalizing phases give a normalized pair over the same roots. -/
theorem normalize_prime_power [Group G] {p n : ℕ} (hp : p.Prime)
    (hc : p ∣ Fintype.card G + 1) {A B : G → ℂ}
    (h : (A, B) ∈ legendrePairs (p ^ (n + 1)) G) :
    ∃ a b, IsUniqueNormalizingPhase (p ^ (n + 1)) A a ∧
      IsUniqueNormalizingPhase (p ^ (n + 1)) B b ∧
      (phase a A, phase b B) ∈ normalizedPairs (p ^ (n + 1)) G := by
  obtain ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ := prime_power_principals hp hc h
  have hk : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have ua := inverse_normalizes hk ha hA
  have ub := inverse_normalizes hk hb hB
  exact ⟨_, _, ua, ub, ⟨phase_row _ ua.1 A h.1, phase_row _ ub.1 B h.2.1,
    phase_lags hk ua.1 ub.1 h.2.2⟩, ua.2.1, ub.2.1⟩

end ConductorDescent
