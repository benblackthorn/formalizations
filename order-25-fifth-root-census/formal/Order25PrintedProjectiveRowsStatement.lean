module

public import Order25ProjectiveKernelStatement

/-! Define translation on the projective row classes and state the induced action. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapData (phase)
open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord Word readWord wordClass)

/-- Exponent readings of the original entries, without projective or ordinary relabelling. -/
@[expose] def ReadsOriginal (H : Square) (e : Axis → Word) : Prop :=
  ∀ i j, H i j = phase (e i j)

/-- The class of the exponent row at i modulo constant words. -/
@[expose] def originalRowClass (e : Axis → Word) (i : Axis) : ProjectiveWord :=
  wordClass (e i)

/-- Addition in the projective quotient, using its fixed-anchor representatives. -/
@[expose] def translateClass (q v : ProjectiveWord) : ProjectiveWord :=
  wordClass (fun j => readWord q j + readWord v j)

/-- The original projective rows are distinct and nonzero translations fix none. -/
@[expose] def originalProjectiveRowsClaim : Prop :=
  ∀ H : Square, butson H →
    (∃ e : Axis → Word, ReadsOriginal H e) ∧
    ∀ e : Axis → Word, ReadsOriginal H e →
      Function.Injective (originalRowClass e) ∧
      ∀ v : ProjectiveWord, Moves e v → v ≠ wordClass 0 → ∀ i : Axis,
        ∃! j : Axis, originalRowClass e j = translateClass (originalRowClass e i) v ∧ j ≠ i

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
end
