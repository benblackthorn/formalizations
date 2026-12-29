module

public import Order25GapPairBasicProduct
public import Order25LinesEntries
import Order25UnionTranspose
import Order25LinesExtract
import Order25GapPairOrdinaryFlip
import Order25GapPairOrdinaryAngular

public section

/- The literal physical domain, not a chart or separation premise. The original
   B.D stores key before row. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (Chart Decodes tone_inj)
open General (letter)

/-- Store the chart offset with the row coordinate before the fibre coordinate. -/
def byRow (B : Chart) : PhaseTable := fun p => B.D p.2 p.1

theorem decode_read {A : EMatrix} {B : Chart} (e : Decodes (entries phase A) B) :
    Compare A (letter B.π (byRow B)) := by
  obtain ⟨R,S,a,b,read⟩ := e
  refine compare_iff.mpr ⟨R,S,fun i => -a i,fun j => -b j,?_⟩
  intro i j
  have d : A (R i) (S j) = letter B.π (byRow B) i j + a i + b j := tone_inj (read i j)
  rw [d]
  ring

theorem transpose_B {A : EMatrix} (h : physicalB A) : physicalB (transposed A) :=
  _root_.Order25.RowIncidence.Physical.butson_flip (H := entries phase A) h

theorem physical_complete {A : EMatrix} (h : physicalB A) : Complete A :=
  ⟨h.2,(transpose_B h).2⟩

theorem row_placement {A : EMatrix} (hb : physicalB A) (hr : physicalR A)
    (off : (angular phase A 1).charpoly ≠ fourier) (high : 48 ≤ signed phase A) :
    ∃ D, Compare A (chart D) := by
  obtain ⟨B,e⟩ := LegendrePairs.Order25.Lines.extract (H := entries phase A) hb hr
  have m := decode_read (A := A) (B := B) e
  have h := high.trans (compare_signed m (physical_complete hb)).le
  have clean : (angular phase (letter B.π (byRow B)) 1).charpoly ≠ fourier :=
    fun p => off ((compare_angular m 1).trans p)
  obtain ⟨D,d⟩ := General.UniformCase.collapse h clean
  exact ⟨D,compare_join m d⟩

theorem at_threshold {A : EMatrix} (h : admissible A) (high : 48 ≤ signed phase A) :
    Charted A := by
  obtain ⟨hb,arm,off⟩ := (admissible_iff A).mp h
  rcases arm with hr|hc
  · obtain ⟨D,m⟩ := row_placement hb hr off high
    exact ⟨D,Or.inl m⟩
  · have clean : (angular phase (transposed A) 1).charpoly ≠ fourier :=
      fun e => off ((flip_angular A 1).trans e)
    have top := high.trans (flip_signed (physical_complete hb)).le
    obtain ⟨D,m⟩ := row_placement (transpose_B hb) hc clean top
    exact ⟨D,Or.inr m⟩

theorem exclusion : Outside :=
  outside_intro (fun _ h high => at_threshold h high)

theorem physical_maximum :
    IsGreatest values 48 ∧
      ∀ A : EMatrix, admissible A → (signed phase A = 48 ↔ locus A) :=
  outside_bounds exclusion

theorem before_counts :
    IsGreatest values 48 ∧ admissible witness ∧ admissible mate ∧
    signed phase witness = 48 ∧ defect ℝ phase witness = 64 ∧ defect ℝ phase mate = 64 ∧
    defect ℚ phase witness = 16 ∧ defect ℚ phase mate = 40 ∧
    (∀ w : Fˣ, (angular phase witness w).charpoly = (angular phase mate w).charpoly) ∧
    ∀ A : EMatrix, admissible A → (signed phase A = 48 ↔ locus A) := by
  obtain ⟨w,m,s,r,r',q,q',match_clock⟩ := exact_slots
  exact ⟨physical_maximum.1,w,m,s,r,r',q,q',match_clock,physical_maximum.2⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
