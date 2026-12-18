module

public import ConductorDescent.Interval.AssemblyBuild
import ConductorDescent.Interval.EndpointFamilies
import ConductorDescent.Interval.EndpointCycles

/-!
# Descent after signing for least prime at least eleven

At the endpoint the cycle decomposition and coverage theorem
give a starting pair over the least prime. Below it, uniformity
with at most three cycles gives literal descent instead.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {P : (G → ℂ) × (G → ℂ)}

theorem at_endpoint (hk : 1 < k) (least : p = k.minFac) (lo : 11 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (pair : P ∈ normalizedPairs k G) : Local k p P := by
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have pd : p ∣ k := least ▸ Nat.minFac_dvd _
  refine ⟨p, 4, pp, pd, endpoint_cycles hk least lo n pair, ?_,
    fun regular => (regular (.inr ⟨n, lo⟩)).elim⟩
  by_cases h : P ∈ normalizedPairs p G
  · exact ⟨P, h.1⟩
  obtain ⟨C, ⟨⟨⟨Q, U⟩, hit, _⟩, _⟩, _⟩ :=
    (endpoint_families k p G hk least lo n ft).1 P ⟨pair, h⟩
  exact ⟨Q, hit.1.1⟩

theorem below_endpoint (ko : Odd k) (least : 7 ≤ k.minFac)
    (ft : FeitThompson G) (pair : P ∈ normalizedPairs k G)
    (short : ∃ r h : ℕ, r.Prime ∧ r ∣ k ∧ h ≤ 3 ∧ Parts h r P) : Local k p P := by
  obtain ⟨r, h, rp, rd, small, parts⟩ := short
  have hit := parts.short ko least rp rd ft pair small
  exact ⟨r, h, rp, rd, parts, ⟨P, hit.1⟩, fun _ => hit⟩

theorem large (hk : 1 < k) (ko : Odd k) (least : p = k.minFac) (lo : 11 ≤ p)
    (hi : Fintype.card G ≤ 4 * p - 1) (ft : FeitThompson G)
    (norm : Normalizes k G)
    (short : Fintype.card G < 4 * p - 1 → ∀ P ∈ normalizedPairs k G,
      ∃ r h : ℕ, r.Prime ∧ r ∣ k ∧ h ≤ 3 ∧ Parts h r P) :
    (legendrePairs k G).Nonempty → Result k p G := by
  apply build ko least (by omega) norm
  intro P h
  rcases hi.eq_or_lt with n | n
  · exact at_endpoint hk least lo n ft h
  exact below_endpoint ko (by omega) ft h (short n _ h)

end ConductorDescent.Interval.Assembly
