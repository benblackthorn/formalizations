module

public import Order25GapPairOrdinaryFrame
public import Order25GapPairLapGate
import Order25GapPairOrdinaryFlip
import Order25GapPairOrdinaryAngular
import Order25GapPairLapForce
import Order25GapPairLapAngular

public section

/- Every specialLabel chart and both ordinary orientations. Neither
   the contour of the other color profiles nor any quotient count is assumed. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips

/-- The eight surviving coefficients after centering and removing the phase gauge. -/
def reduced (T : PhaseTable) : Eight := extract (centerTable T)

theorem normalized_read (T : PhaseTable) :
    Compare (chart T) (matrix (normal (reduced T))) := by
  rw [← place_back T]
  exact compare_reverse (A := matrix (normal (reduced T))) (B := matrix (centerTable T))
    (strip_ordinary (produces (centerTable T)))

theorem chart_bound (T : PhaseTable) : signed phase (chart T) ≤ 48 := by
  rw [compare_signed (normalized_read T) (gram_chart T)]
  exact forty_eight _

theorem chart_five (T : PhaseTable) :
    signed phase (chart T) = 48 ↔ FiveReads (reduced T) ∧ keep3 (reduced T) ≠ (0,0,0) := by
  rw [compare_signed (normalized_read T) (gram_chart T),normalized,
    ← exact_gate,gate_iff]

theorem chart_extract (T : PhaseTable) (h : signed phase (chart T) = 48) :
    keep3 (reduced T) ≠ (0,0,0) ∧ Compare (chart T) (shifted (keep3 (reduced T))) := by
  obtain ⟨test,nz⟩ := (chart_five T).mp h
  have form := test_extract (reduced T) test
  have read := normalized_read T
  rw [form,lift_eq,shifted_slot] at read
  exact ⟨nz,read⟩

/-- One orientation of the matrix admits the exceptional profile with some phase table. -/
@[expose]
def Charted (A : EMatrix) : Prop :=
  ∃ T : PhaseTable, Compare A (chart T) ∨ Compare (transposed A) (chart T)

theorem read_out {A : EMatrix} {T : PhaseTable}
    (h : Compare A (chart T) ∨ Compare (transposed A) (chart T)) :
    Complete A ∧ signed phase A = signed phase (chart T) ∧
    ∀ w, (angular phase A w).charpoly = (angular phase (chart T) w).charpoly := by
  rcases h with h|h
  · have g := gram_compare (compare_reverse h) (gram_chart T)
    exact ⟨g,compare_signed h g,compare_angular h⟩
  · have g := gram_compare (compare_reverse h) (gram_chart T)
    exact ⟨gram_flip g,(flip_signed (gram_flip g)).trans (compare_signed h g),
      fun w => (flip_angular A w).trans (compare_angular h w)⟩

theorem locus_attains {A : EMatrix} (h : locus A) :
    signed phase A = 48 ∧
    ∀ w, (angular phase A w).charpoly = (angular phase mate w).charpoly := by
  obtain ⟨z,nz,h⟩ := h
  have e := read_out (A := A) (T := place (small z)) h
  exact ⟨e.2.1.trans ((shifted_result z).2.2.2.2.mpr nz),
    fun w => (e.2.2 w).trans (shifted_match z w)⟩

theorem charted_result {A : EMatrix} (h : Charted A) :
    signed phase A ≤ 48 ∧ (signed phase A = 48 ↔ locus A) := by
  obtain ⟨T,placement⟩ := h
  have e := (read_out placement).2.1
  refine ⟨e.le.trans (chart_bound T),?_,fun g => (locus_attains g).1⟩
  intro top
  obtain ⟨nz,t⟩ := chart_extract T (e.symm.trans top)
  refine ⟨keep3 (reduced T),nz,?_⟩
  exact placement.imp (fun p => compare_join p t) (fun p => compare_join p t)

theorem witness_in_locus : locus witness :=
  ⟨(4,2,2),witness_shift.1,Or.inl in_shift_order⟩

theorem witness_at_top : signed phase witness = 48 := (locus_attains witness_in_locus).1

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
