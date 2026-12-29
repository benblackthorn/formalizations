module

public import Cyc22EraseLiveLabels
public import Cyc22EraseFourPairFixed
public import Cyc22EraseFourMatrixPhysical

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical

attribute [local irreducible] rankTen
open Split (width)

variable {q : ℂ} {X Y : Finset G}

theorem walls (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    width X = 5 ∧ (Split.paired Y).card ≤ 4 ∧ (Split.paired X).card < 4 ∧
      (Split.paired Y).card ≠ (Split.paired X).card ∧
      2 ≤ max (Split.paired Y).card (Split.paired X).card := by
  have bound := sharp_cover hq (X,Y) n.1
  rw [LiveTwo.sector n, short, sharp_iff] at bound
  obtain ⟨⟨_,lo,hi,small,wide,ne⟩,large⟩ := bound
  exact ⟨le_antisymm hi lo, small, wide, ne, large⟩

theorem current (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    (X,Y) ∈ Four.original q true ∧
    Four.assignment (X,Y) = ((Split.paired Y).card, (Split.paired X).card) ∧
    (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) := by
  have wide := (walls hq n short).1
  have key := LiveTwo.sector n
  rw [short,wide] at key
  have mem : (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) :=
    (motion_read hq _).mpr ⟨⟨n.1,n.2.1⟩,key⟩
  refine ⟨?_, ?_, mem⟩
  · unfold Four.original
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1, ?_⟩
    simpa only [wallIndex, minority_width, wide, short] using (show min (5 : ℕ) 4 = 4 by decide)
  · simp [Four.assignment, minority_width, wide, short, Four.doubled, Split.paired, Split.vacant]

theorem three_omissions (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    ¬ ((Split.paired Y).card = 0 ∧ (Split.paired X).card = 2) ∧
    ¬ ((Split.paired Y).card = 2 ∧ (Split.paired X).card = 0) ∧
    ¬ ((Split.paired Y).card = 3 ∧ (Split.paired X).card = 1) := by
  obtain ⟨orig, order, _⟩ := current hq n short
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u,v⟩
    rw [u,v] at order
    exact Four.Paley.excluded02 (k := true) hq ⟨⟨(X,Y),orig⟩,order⟩
  · rintro ⟨u,v⟩
    rw [u,v] at order
    exact Four.Paley.stationary_only hq ⟨⟨(X,Y),orig⟩,order⟩
  · rintro ⟨u,v⟩
    rw [u,v] at order
    exact Four.ThirtyOne.no_moving hq (Four.ThirtyOne.Direct.physical hq)
      ⟨⟨(X,Y),orig⟩,order⟩

/-- Remaining pairs of paired counts in the moving sector. -/
@[expose] def Remaining (u v : ℕ) : Prop :=
  (v = 0 ∧ (u = 3 ∨ u = 4)) ∨
  (v = 1 ∧ (u = 2 ∨ u = 4)) ∨
  (v = 2 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
  (v = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4))

theorem labels (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    Live q X Y ∧ width X = 5 ∧
    (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) ∧
    Remaining (Split.paired Y).card (Split.paired X).card := by
  obtain ⟨wide,small,cap,ne,big⟩ := walls hq n short
  refine ⟨LiveTwo.live n, wide, (current hq n short).2.2, ?_⟩
  obtain ⟨first,second,third⟩ := three_omissions hq n short
  have classify : ∀ u : Fin 5, ∀ v : Fin 4, u.val ≠ v.val → 2 ≤ max u.val v.val →
      ¬ (u.val = 0 ∧ v.val = 2) → ¬ (u.val = 2 ∧ v.val = 0) →
      ¬ (u.val = 3 ∧ v.val = 1) → Remaining u.val v.val := by
    unfold Remaining
    decide
  exact classify ⟨_,Nat.lt_succ_of_le small⟩ ⟨_,cap⟩ ne big first second third

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
