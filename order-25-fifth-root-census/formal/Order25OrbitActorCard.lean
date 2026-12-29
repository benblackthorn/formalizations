module

public import Order25OrbitActorCore
public import Mathlib.Data.Fintype.Card
import Order25OrbitStabilizerActor
import Mathlib.Data.Fintype.Prod

public section

/- Count on the original row labels b. Rank r of the elementary abelian group corresponds to
order 5^r. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized

/-- The labels of the dephased rows whose addition preserves the row set. -/
abbrev Targets (A : Table) (a d : Site) := {b : Site // Carries A a d b}

variable {A : Table} {d : Site}

/-- Read the target row of the base label a under a normalized symmetry. -/
@[expose]
def atRow (a : Site) (p : Actor A d) : Targets A a d :=
  ⟨p.val.rows a, by exact actor_carries p.property.1 p.property.2.1 a d⟩

theorem read_base (a : Site) (p : Actor A d) :
    N A a d (atRow a p).val = displacement p.val := by
  funext j
  change N A a d (p.val.rows a) j = -p.val.g j
  rw [actor_base p.property.1 p.property.2.1, p.property.2.2, neg_zero, sub_zero]

theorem at_injective (a : Site) (sep : Function.Injective (fun i => cls (A i))) :
    Function.Injective (atRow (A := A) (d := d) a) := by
  intro p q e
  apply image_injective sep
  apply Subtype.ext
  change cls (displacement p.val) = cls (displacement q.val)
  rw [← read_base a p, ← read_base a q, e]

theorem at_surjective (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    Function.Surjective (atRow (A := A) (d := d) a) := by
  intro b
  obtain ⟨p,read,cols,base,_,g⟩ := make_actor a d b.val b.property sep
  have anchor : p.g d = 0 := by
    rw [g d]
    simp only [N, sub_self, neg_zero]
  refine ⟨⟨p,read,cols,anchor⟩, ?_⟩
  exact Subtype.ext base

/-- For distinct projective rows the image of a uniquely specifies a normalized row symmetry. -/
noncomputable def targetEquiv (a d : Site)
    (sep : Function.Injective (fun i => cls (A i))) : Actor A d ≃ Targets A a d where
  toFun := atRow a
  invFun b := Classical.choose (at_surjective a d sep b)
  left_inv p := at_injective a sep (Classical.choose_spec (at_surjective a d sep (atRow a p)))
  right_inv b := Classical.choose_spec (at_surjective a d sep b)

/-- Enumerate the row labels that satisfy the additive translation test. -/
@[instance_reducible] def targetTable (A : Table) (a d : Site) : Fintype (Targets A a d) := by
  letI : DecidablePred (Carries A a d) := fun b => by unfold Carries; infer_instance
  exact inferInstance

/-- Enumerate normalized row symmetries by their images of a chosen row. -/
@[instance_reducible]
noncomputable def actorTable (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    Fintype (Actor A d) := by
  letI := targetTable A a d
  exact Fintype.ofEquiv (Targets A a d) (targetEquiv a d sep).symm

/-- Enumerate the projective translation kernel through normalized symmetries of distinct rows. -/
@[instance_reducible]
noncomputable def kernelTable (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    Fintype (Kernel A) := by
  letI := actorTable a d sep
  exact Fintype.ofEquiv (Actor A d) (correspondence a d sep)

/-- The number of row labels that pass the translation test at the specified base sites. -/
@[expose]
def targetCount (A : Table) (a d : Site) : ℕ :=
  @Fintype.card (Targets A a d) (targetTable A a d)

/-- The number of table symmetries with fixed column labels and column phase zero at d. -/
noncomputable def actorCount (a d : Site) (sep : Function.Injective (fun i => cls (A i))) : ℕ :=
  @Fintype.card (Actor A d) (actorTable a d sep)

/-- The order of the projective row kernel computed from the normalized symmetries. -/
noncomputable def kernelCount (a d : Site) (sep : Function.Injective (fun i => cls (A i))) : ℕ :=
  @Fintype.card (Kernel A) (kernelTable a d sep)

theorem counts (a d : Site) (sep : Function.Injective (fun i => cls (A i))) :
    actorCount a d sep = kernelCount a d sep ∧ actorCount a d sep = targetCount A a d := by
  let := targetTable A a d
  let := actorTable a d sep
  let := kernelTable a d sep
  exact ⟨Fintype.card_congr (correspondence a d sep), Fintype.card_congr (targetEquiv a d sep)⟩

/-- With the exponent-five laws, the rank-r order test is identical
    on original partners, normalized actors and projective translations. -/
theorem rank_test (a d : Site) (sep : Function.Injective (fun i => cls (A i))) (r : ℕ) :
    (targetCount A a d = 5^r ↔ actorCount a d sep = 5^r) ∧
    (actorCount a d sep = 5^r ↔ kernelCount a d sep = 5^r) := by
  obtain ⟨hk,hb⟩ := counts a d sep
  rw [← hk, ← hb]
  exact ⟨Iff.rfl,Iff.rfl⟩

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized
