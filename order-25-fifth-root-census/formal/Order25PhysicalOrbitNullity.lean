module

public import Order25WeightedOrbitNullity
public import Order25SpectrumPacket
public import Order25GapPairGeneralRank
import Order25LinesTone

/-! Bound the real nullity by the orbit labels and evaluate the bound at zero offset. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays Rayspace letter Paths advance startRay endRay start_next next_start toll)
open Spectral (Grid)
open LegendrePairs.Order25.Lines (tone tone_zero tone_ne_zero)
open LegendrePairs.Order25.WeightedOrbit (Representatives Solutions)

/-- The physical routed multiplier, including the original negative charge. -/
@[expose] def physicalGain (P : Rays) (T : PhaseTable) (i : Grid) : ℂ :=
  tone (charge P T i)

private theorem rays_mem_iff (P : Rays) (T : PhaseTable) (f : Grid → ℂ) :
    (fun a p => f (a,p)) ∈ Rayspace P T ↔ f ∈ Solutions (along P) (physicalGain P T) := by
  rw [General.paths_iff]
  constructor
  · intro hp i
    obtain ⟨a,p⟩ := i
    have e := hp a (advance P a p)
    rw [start_next] at e
    exact e
  · intro hf a c
    have e : f (a,startRay P a c) =
        physicalGain P T (a,startRay P a c) * f (along P (a,startRay P a c)) :=
      hf (a,startRay P a c)
    simpa only [physicalGain,charge,along,next_start] using e

/-- Uncurrying these same physical modes preserves the exact weighted equations. -/
def physicalModesEquiv (P : Rays) (T : PhaseTable) :
    Rayspace P T ≃ₗ[ℂ] Solutions (along P) (physicalGain P T) where
  toFun x := ⟨fun i => x.val i.1 i.2, (rays_mem_iff P T _).mp (by
    change x.val ∈ Rayspace P T
    exact x.property)⟩
  invFun y := ⟨fun a p => y.val (a,p), (rays_mem_iff P T y.val).mpr y.property⟩
  left_inv x := by
    apply Subtype.ext
    funext a p
    rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    rcases i with ⟨a,p⟩
    rfl
  map_add' x y := by
    apply Subtype.ext
    funext i
    rfl
  map_smul' a x := by
    apply Subtype.ext
    funext i
    rfl

private theorem physicalGain_zero (P : Rays) : physicalGain P 0 = (fun _ => 1) := by
  funext i
  have h : charge P 0 i = 0 := by simp [charge,toll]
  rw [physicalGain,h,tone_zero]

/-- One physical coordinate per original routed orbit is an upper bound at every offset. -/
theorem real_nullity_le_profile_labels {J : Type*} [Fintype J]
    (P : Rays) (r : Representatives (along P) J) (T : PhaseTable) :
    GapData.defect ℝ (letter P T) + 49 ≤ Fintype.card J := by
  calc
    _ = Module.finrank ℂ (Rayspace P T) := General.real_size P T
    _ = Module.finrank ℂ (Solutions (along P) (physicalGain P T)) :=
      (physicalModesEquiv P T).finrank_eq
    _ ≤ _ := LegendrePairs.Order25.WeightedOrbit.finrank_le_representatives r
      (fun i => tone_ne_zero (charge P T i))

/-- At the actual zero offset, all original routed orbit coordinates are free. -/
theorem real_nullity_zero_profile_labels {J : Type*} [Fintype J]
    (P : Rays) (r : Representatives (along P) J) :
    GapData.defect ℝ (letter P 0) + 49 = Fintype.card J := by
  calc
    _ = Module.finrank ℂ (Rayspace P 0) := General.real_size P 0
    _ = Module.finrank ℂ (Solutions (along P) (physicalGain P 0)) :=
      (physicalModesEquiv P 0).finrank_eq
    _ = _ := by
      rw [physicalGain_zero P]
      exact LegendrePairs.Order25.WeightedOrbit.finrank_one_eq_representatives r

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
