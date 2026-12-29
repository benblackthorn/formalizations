module

public import Cyc22EraseLiveMarks
public import Cyc22EraseLiveSweep

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (width)

variable {q : ℂ} {X Y : Finset G}

theorem no_one (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (wide : width X = 5) (short : width Y = 4)
    (choice : (Split.paired Y).card = 2 ∨ (Split.paired Y).card = 4) :
    (Split.paired X).card ≠ 1 := by
  intro one
  obtain ⟨n,i,j,d,V,nz,live,f,keep⟩ := Deck.on_faces hq src wide short one
  have aligned : (Split.paired V).card = (Split.paired Y).card := (Deck.retained f).symm.trans keep
  rw [← aligned] at choice
  rcases Deck.picked hq n i j d nz live f choice (Deck.desk n i j d) with
    ⟨rfl,sel⟩|⟨rfl,sel⟩
  · exact Deck.reject (M := Deck.A) hq (Or.inl rfl) live sel
  · exact Deck.reject_flipped hq live sel

/-- Later paired-count alternatives for the fourth wall. -/
@[expose] def Later (u v : ℕ) : Prop :=
  (v = 2 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
  (v = 3 ∧ (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4))

theorem after_one (hq : IsPrimitiveRoot q 22) (n : LiveBridge.Narrow q X Y)
    (short : width Y = 4) :
    Live q X Y ∧ width X = 5 ∧
    (X,Y) ∈ motionCell q (4,5,(Split.paired Y).card,(Split.paired X).card) ∧
    Later (Split.paired Y).card (Split.paired X).card := by
  obtain ⟨src,wide,mem,remaining⟩ := after_zero hq n short
  refine ⟨src,wide,mem,?_⟩
  rcases remaining with ⟨one,kind⟩|tail
  · exact (no_one hq src wide short kind one).elim
  exact tail

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
