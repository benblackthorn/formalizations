module

public import Order25PrimaryCycleProduct
public import Order25GapPairGeneralRank

/-! Identify the Fourier modes of physical velocities and recover the real dimension. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open GapPair.Projected.General
  (Rayspace letter startRay endRay toll advance start_next paths_iff real_size)

variable (p : Equiv.Perm Grid) (π : ProfileData.Directions) (D : PhaseTable)
variable (hp : ∀ i, p i = primaryFrequencyStep π i)

/-- A complete physical edge in its original order. No opaque value of
advance is unfolded, and no sign is inferred from a cycle count. -/
private theorem edge (a c : Axis) :
    primaryFrequencyStep π (a,startRay π a c) = (c,endRay π a c) := by
  rcases a with ⟨s,k⟩
  rcases c with ⟨r,j⟩
  have e (u v : F) : u + (v-u) = v := by ring
  simp only [primaryFrequencyStep,startRay,endRay,e,Equiv.symm_apply_apply]

private theorem edge_gain (a c : Axis) :
    primaryFrequencyGain π D (a,startRay π a c) = -(toll D a c) := by
  unfold primaryFrequencyGain
  rw [edge]
  unfold toll
  ring

include hp in
private theorem read_modes (v : Grid → ℂ) :
    (fun a b => v (a,b)) ∈ Rayspace π D ↔ v ∈ Global p π D := by
  rw [paths_iff]
  change (∀ a c, v (a,startRay π a c) =
      phase (-(toll D a c)) * v (c,endRay π a c)) ↔
    ∀ i, v i = phase (primaryFrequencyGain π D i) * v (p i)
  have on_edge (a c : Axis) : p (a,startRay π a c) = (c,endRay π a c) :=
    (hp _).trans (edge π a c)
  constructor
  · rintro h ⟨a,b⟩
    have H (c : Axis) : v (a,startRay π a c) =
        phase (primaryFrequencyGain π D (a,startRay π a c)) * v (p (a,startRay π a c)) := by
      rw [edge_gain,on_edge]
      exact h a c
    simpa only [start_next] using H (advance π a b)
  · intro h a c
    simpa only [edge_gain,on_edge] using h (a,startRay π a c)

/-- Actual velocity modes and the four-coordinate equations before
dephasing. This uses the whole ordered ray system, at every offset. -/
def physicalEquiv (hp : ∀ i, p i = primaryFrequencyStep π i) :
    ↥(Rayspace π D) ≃ₗ[ℂ] ↥(Global p π D) where
  toFun v := ⟨fun i => v.val i.1 i.2,
    (read_modes p π D hp (fun i => v.val i.1 i.2)).mp v.property⟩
  invFun w := ⟨fun a b => w.val (a,b),(read_modes p π D hp w.val).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hp in
theorem real_size_parts :
    defect ℝ (letter π D) + 49 = Module.finrank ℂ (Parts p π D) := by
  calc
    _ = Module.finrank ℂ (Rayspace π D) := real_size π D
    _ = Module.finrank ℂ (Global p π D) := (physicalEquiv p π D hp).finrank_eq
    _ = _ := (decomposeCycles p π D).finrank_eq

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
