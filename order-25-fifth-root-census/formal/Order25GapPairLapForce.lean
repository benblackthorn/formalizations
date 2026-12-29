module

public import Order25GapPairLapGate
public import Order25GapPairLapSample
import Order25GapPairLapLive

public section

/- A saturated real rank forces the two-lap bill to vanish at every
   mixed site, whether the sampled representative is before or after the turn. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

theorem paid_at_top (d : Sheet) (h : 113 ≤ Module.finrank ℂ ↥(Active d)) :
    Paid d := by
  intro s r p hp
  by_cases hr : r=0
  · subst r
    have spin : Gauge.spin s 0=0 := (Gauge.spin_law s 0).2.1.mpr (Or.inr rfl)
    have noCost : lap d s 0 p = 0 := by simp [lap,leg,cross]
    rw [spin,noCost,zero_add]
  let t : NZ := ⟨r,hr⟩
  let u : NZ := ⟨p,hp⟩
  obtain ⟨x,nz⟩ := enforced d h (u,Reset.lane s t)
  have ok := (active_iff d _).mp x.property
  obtain ⟨start,_,turn⟩ := Reset.lane_rules s t
  change node x.val (Reset.base (Reset.lane s t)) 4 p
    (Reset.start (Reset.lane s t)).val ≠ 0 at nz
  rw [start] at nz
  rcases turn with same|other
  · rw [same] at nz
    exact live_bill ok s r p hp nz
  · have spin : (Reset.again s t).val=Gauge.spin s r := Reset.raw s t
    rw [other,spin] at nz
    have pair := live_bill ok s (Gauge.spin s r) p hp nz
    rw [(Gauge.spin_law s r).1,add_comm] at pair
    exact pair

theorem forced_form (b : Eight) (h : 64 ≤ defect ℝ phase (matrix (normal b))) :
    b = lift3 (keep3 b) := by
  apply (gate_iff b).mp
  apply paid_at_top
  rw [← measured]
  exact Nat.add_le_add_right h 49

theorem forty_eight (d : Sheet) : signed phase (matrix d) ≤ 48 := by
  have r := real_ceiling d
  have q := rational_floor d
  unfold signed
  omega

theorem forced_triple (b : Eight) (e : signed phase (matrix (normal b)) = 48) :
    b = lift3 (keep3 b) ∧ keep3 b ≠ (0,0,0) := by
  have q := rational_floor (normal b)
  have r := real_ceiling (normal b)
  have high : 64 ≤ defect ℝ phase (matrix (normal b)) := by
    unfold signed at e
    omega
  have form := forced_form b high
  refine ⟨form,?_⟩
  intro zero
  have dead : matrix (normal b) = mate := by rw [form,lift_eq,shifted_slot,zero,zero_slot]
  rw [dead,signed,named_values.2.2.1,named_values.2.2.2.2.1] at e
  exact (by decide : ¬ ((64 : ℤ) - (40 : ℤ) = 48)) e

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
