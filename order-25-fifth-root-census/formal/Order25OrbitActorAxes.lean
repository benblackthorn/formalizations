module

public import Order25OrbitMoveWord
public import Order25OrbitActorCard
import Mathlib.Data.Fintype.Prod

public section

/- Swap the two original axes, including their basepoints. No independent
   second table, label relabelling, census, or fixed-class hypothesis. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
open TransposeJoin

/-- Symmetries that fix row labels and have row phase zero at the chosen site a. -/
abbrev ColumnActor (A : Table) (a : Site) :=
  {p : Move // Reads p A A ∧ p.rows = Equiv.refl Site ∧ p.f a = 0}

/-- Transposing a table identifies its normalized row symmetries with column symmetries. -/
@[expose]
def turnActor (A : Table) (d : Site) : Actor A d ≃ ColumnActor (T A) d where
  toFun p := ⟨flip p.val,flipped p.property.1,p.property.2.1,p.property.2.2⟩
  invFun q := ⟨flip q.val,flipped q.property.1,q.property.2.1,q.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {A : Table}

/-- Adding dephased column b sends every dephased column to a column of the same table. -/
def ColCarries (A : Table) (a d b : Site) : Prop :=
  ∀ j, ∃ k, ∀ i, N A a d i k = N A a d i j + N A a d i b

theorem swap_N (A : Table) (a d i j : Site) :
    N (T A) d a j i = N A a d i j := by
  unfold N T
  ring

theorem swap_test (A : Table) (a d b : Site) :
    Carries A a d b ↔ ColCarries (T A) d a b := by
  simp only [Carries, ColCarries, swap_N]

/-- The column labels whose normalized columns preserve the column set under addition. -/
abbrev ColTargets (A : Table) (a d : Site) := {b : Site // ColCarries A a d b}

/-- Exchange the base sites to read row translations as column translations after transpose. -/
def turnTargets (A : Table) (a d : Site) : Targets A a d ≃ ColTargets (T A) d a where
  toFun b := ⟨b.val,(swap_test A a d b.val).mp b.property⟩
  invFun b := ⟨b.val,(swap_test A a d b.val).mpr b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate the columns that pass the test for translation of the dephased column set. -/
@[instance_reducible] def columnTable (A : Table) (a d : Site) : Fintype (ColTargets A a d) := by
  letI : DecidablePred (ColCarries A a d) := fun b => by unfold ColCarries; infer_instance
  exact inferInstance

/-- Number of column labels that satisfy the additive translation test. -/
def columnCount (A : Table) (a d : Site) : ℕ :=
  @Fintype.card (ColTargets A a d) (columnTable A a d)

theorem labels_turn (A : Table) (a d : Site) :
    targetCount A a d = columnCount (T A) d a := by
  let := targetTable A a d
  let := columnTable (T A) d a
  exact Fintype.card_congr (turnTargets A a d)

/-- Both the normalized actor and the projective kernel give the
    literal column count of the transpose. No factor of five. -/
theorem counts_turn (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    actorCount a d sep = columnCount (T A) d a ∧
    kernelCount a d sep = columnCount (T A) d a := by
  obtain ⟨hk,hb⟩ := counts a d sep
  have e := hb.trans (labels_turn A a d)
  exact ⟨e,hk.symm.trans e⟩

theorem rank_turn (a d : Site) (sep : Function.Injective (fun i => cls (A i))) (r : ℕ) :
    kernelCount a d sep = 5^r ↔ columnCount (T A) d a = 5^r := by
  rw [(counts_turn a d sep).2]

/-- Some nonconstant word preserves the projective column set by translation. -/
@[expose]
def HasColumn (A : Table) : Prop :=
  ∃ v : Vec, cls v ≠ cls nullVec ∧ ∀ z : Space,
    (∃ j, cls (fun i => A i j + v i) = z) ↔ ∃ k, cls (fun i => A i k) = z

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
