module

public import ConductorDescent.Applications.SharpData
import ConductorDescent.Applications.PlaneCandidate
import ConductorDescent.Applications.PlaneTested
import ConductorDescent.Applications.PlaneCorrelation
import ConductorDescent.Applications.PlaneEnergy
import ConductorDescent.Applications.PlaneScan

/-!
# No feasible pair of five-slot lists at order 125

Any pattern satisfying the support and lifting constraints would
appear in the first mask. Its imbalance assignment would appear
in the second. On those two bits the scalar energy cannot be 200.
-/

public section

namespace ConductorDescent.Plane

open SharpData

theorem exclusion (u v : Fin 5 → Fin 25) (hp : Pattern u v) (f g : Fin 25 → Fin 5) :
    ¬ Parity u v f g := by
  intro hm
  obtain ⟨a, b, c, ha, hab, hbc, hc, hl⟩ := numbering hp
  obtain ⟨t, ht⟩ := allocation hp hl
  have he := sign_test ht hp (tested ha hab hbc hc)
  obtain ⟨s, hs⟩ := assignment ht hm
  unfold checkSigns at he
  have hn := scan_index he hs.smallSign (correlations_at hs hm 12 le_rfl)
  have hw : (score t s 0 : ℤ) + (score t s 1 : ℤ) = 200 := by
    rw [hs.score (r := 0) (by decide), hs.score (r := 1) (by decide)]
    exact hm.2.2.2.2.1
  rw [bne_iff_ne] at hn
  omega

end ConductorDescent.Plane
