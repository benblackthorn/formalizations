module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.CommonPrime
import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Boundary.Splitting

/-!
# From normalized rows to the full conclusion

Take any normalized witness to identify the common prime. For all
other pairs the length determines the same prime and the same number
of cycles. Equality of the normalized sets then gives the inventories
and conductors, including in either exceptional case.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G]

theorem build (ko : Odd k) (least : p = k.minFac)
    (hi : Fintype.card G + 1 ≤ 4 * p) (norm : Normalizes k G)
    (ready : ∀ P ∈ normalizedPairs k G, Local k p P)
    (some : (legendrePairs k G).Nonempty) : Result k p G := by
  obtain ⟨Q, first⟩ := some
  obtain ⟨_, _, _, _, witness⟩ := norm _ first
  obtain ⟨r, j, rp, rd, parts, hit, _⟩ := ready _ witness
  have rh : r ∣ Fintype.card G + 1 := (parts.length rp) ▸ Nat.dvd_mul_left _ _
  obtain ⟨only, eq, low, high⟩ := common_prime_bounds ko least (by omega) hi rp rd rh
  have same {P : (G → ℂ) × (G → ℂ)} {s i} (sp : Nat.Prime s) (sd : s ∣ k) (d : Parts i s P) :
      s = r := by
    exact only s sp sd (by rw [d.length sp]; exact Nat.dvd_mul_left _ _)
  refine ⟨r, rp, rd, rh, only, eq, low, high, ?_, hit, ?_⟩
  · intro A B pair
    obtain ⟨a, ha, b, hb, member⟩ := norm _ pair
    obtain ⟨s, i, sp, sd, d, _⟩ := ready _ member
    obtain rfl := same sp sd d
    obtain rfl := Nat.eq_of_mul_eq_mul_right sp.pos ((d.length sp).symm.trans eq)
    refine ⟨a, b, unique_phase ha member.2.1, unique_phase hb member.2.2,
      member, d.1, d.2.1, d.2.2, fun sets => ?_⟩
    rw [sets] at member
    have ia := (prime_inventory sp eq member.1.1 member.2.1).1
    have ib := (prime_inventory sp eq member.1.2.1 member.2.2).1
    have r3 := odd_ge_three sp (ko.of_dvd_nat sd)
    exact ⟨inventory_conductor r3 low (letter_ne_zero ko.pos.ne' ha) ia,
      inventory_conductor r3 low (letter_ne_zero ko.pos.ne' hb) ib, ia, ib⟩
  intro regular
  apply Set.Subset.antisymm _ (normalized_mono rd)
  intro P hp
  obtain ⟨s, i, sp, sd, d, _, down⟩ := ready P hp
  rw [← same sp sd d]
  exact down regular

end ConductorDescent.Interval.Assembly
