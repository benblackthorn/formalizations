module

public import Cyc22EraseFourShoreWitness
public import Cyc22TwistedLive
public import Cyc22TwistedCyclo
public import Cyc22GateWave

public section

open Cyc22.LengthInterface renaming coeff → raw

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore
open scoped Classical
open ThirtyOne.Sound ThirtyOne.Short
open Cyc22.LengthInterface.Boundary

variable {q : ℂ} {A V : Finset G}

theorem wave_read (q : ℂ) (f : G → ℂ) (i : G) :
    Cyc22.LengthInterface.wave q f i = atRow q f i := by
  change (∑ j : G, raw q i j * f j) = (∑ j : G, f j * raw q i j)
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem hit_iff : Hit q A V ↔ ¬ Gate.Clear q A V := by
  constructor
  · rintro ⟨f,z⟩ clean
    apply z.active
    refine clean f ⟨z.off,?_⟩
    intro i hi
    rw [wave_read,z.ann i hi]
  · intro dirty
    by_contra no
    apply dirty
    intro f h
    by_contra n
    apply no
    refine ⟨f,n,h.1,?_⟩
    intro i hi
    rw [← wave_read,h.2 i hi]

/-- Equality of null tests at original q: the intermediate twisted root is
transported by the cyclotomic zero law, not identified with q. -/
theorem hit_move (hq : IsPrimitiveRoot q 22) (a b : Gate.Step) :
    Hit q A V ↔ Hit q (Gate.move a A) (Gate.move b V) := by
  obtain ⟨r,u⟩ := Gate.Root.twist hq a b
  rw [hit_iff,hit_iff]
  exact not_congr ((Gate.Root.same_clear hq r A V).trans (Gate.clear_move hq u A V))

theorem insert_move (a : Gate.Step) (A : Finset G) (i : G) :
    Gate.move a (insert i A) = insert (Gate.act a i) (Gate.move a A) := by
  ext x
  obtain ⟨j,rfl⟩ := (Gate.act a).surjective x
  rw [Gate.moved,Finset.mem_insert,Finset.mem_insert,Gate.moved,(Gate.act a).injective.eq_iff]

theorem erase_move (b : Gate.Step) (V : Finset G) (i : G) :
    Gate.move b (V.erase i) = (Gate.move b V).erase (Gate.act b i) := by
  ext x
  obtain ⟨j,rfl⟩ := (Gate.act b).surjective x
  simp only [Gate.moved,Finset.mem_erase,ne_eq,(Gate.act b).injective.eq_iff]

theorem mark_move (hq : IsPrimitiveRoot q 22) (a b : Gate.Step) (d : Bool) (i : G) :
    Mark q A V d i ↔
      Mark q (Gate.move a A) (Gate.move b V) d (if d then Gate.act b i else Gate.act a i) := by
  cases d
  · change (i ∉ A ∧ Hit q (insert i A) V) ↔ Gate.act a i ∉ Gate.move a A ∧
      Hit q (insert (Gate.act a i) (Gate.move a A)) (Gate.move b V)
    rw [Gate.moved,hit_move hq a b (A := insert i A) (V := V),insert_move]
  · change (i ∈ V ∧ Hit q A (V.erase i)) ↔ Gate.act b i ∈ Gate.move b V ∧
      Hit q (Gate.move a A) ((Gate.move b V).erase (Gate.act b i))
    rw [Gate.moved,hit_move hq a b (A := A) (V := V.erase i),erase_move]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Shore
