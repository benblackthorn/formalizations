module

public import Order25OrbitActorAxes
public import Mathlib.Data.Fintype.Prod

public section

/- Original row/column bits, not orbit statistics. The finite test ranges
   over partner labels on the same table. Its meaning below is existence
   of a normalized actor, not membership in any supplied roster. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
open TransposeJoin

/-- A normalized row symmetry moves the chosen row a. -/
@[expose]
def RowLive (A : Table) (a d : Site) : Prop :=
  ∃ p : Actor A d, p.val.rows a ≠ a

/-- A normalized column symmetry moves the chosen column d. -/
@[expose]
def ColumnLive (A : Table) (a d : Site) : Prop :=
  ∃ p : ColumnActor A a, p.val.cols d ≠ d

/-- A different label b from a passes the normalized row addition test. -/
@[expose]
def Partner (A : Table) (a d : Site) : Prop :=
  ∃ b : Site, b ≠ a ∧ Carries A a d b

instance partnerDec (A : Table) (a d : Site) : Decidable (Partner A a d) := by
  unfold Partner Carries
  infer_instance

/-- Decide whether a row other than a passes the translation test. -/
@[expose]
def signal (A : Table) (a d : Site) : Bool := decide (Partner A a d)

/-- The two tests for a moving row and column, with the dephasing sites exchanged on transpose. -/
@[expose]
def verdict (A : Table) (a d : Site) : Bool × Bool :=
  (signal A a d,signal (T A) d a)

variable {A B : Table}

theorem flipped_live (A : Table) (a d : Site) :
    RowLive (T A) d a ↔ ColumnLive A a d := by
  constructor
  · intro h
    obtain ⟨p,ne⟩ := h
    exact ⟨turnActor (T A) a p,ne⟩
  · intro h
    obtain ⟨p,ne⟩ := h
    exact ⟨(turnActor (T A) a).symm p,ne⟩

theorem intrinsic (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    signal A a d = true ↔ HasTranslation A := by
  have test : signal A a d = true ↔ Partner A a d := by simp [signal]
  exact test.trans ((recognize A a d).trans (distinct_chart A a d sep)).symm

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
