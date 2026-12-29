module

public import BHP8PeakPhase
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Constructions.SumProd

public section

/- Standard angular component times one finite tick. The four-valued
   label is read from this tick; it is not a third parameter. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

/-- Pair a group coordinate with a finite clock written multiplicatively. -/
abbrev Track (D : Type) (q : ℕ) := D × Multiplicative (Fin q)

/-- The product projections as jointly onto angle and clock coordinates. -/
@[expose] def standard (D : Type) [Group D] [TopologicalSpace D] (q : ℕ) [NeZero q] :
    Coordinates (Track D q) D q where
  angle :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  cont := continuous_fst
  tick x := x.2.toAdd
  open_tick s := by
    let t : Set (Multiplicative (Fin q)) := {i | i.toAdd ∈ s}
    exact (continuous_snd : Continuous (fun g : Track D q => g.2)).isOpen_preimage
      t (isOpen_discrete t)
  step _ _ := rfl
  cover x i := ⟨(x,Multiplicative.ofAdd i),rfl,rfl⟩

variable {D : Type} [Group D] [TopologicalSpace D] {q : ℕ} [NeZero q]

end Butson.EightMoment.PeakBridge
end
