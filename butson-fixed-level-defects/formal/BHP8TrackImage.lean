module

public import BHP8WordHull
public import BHP8Track
public import BHP8ExternalFin
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.ZMod.Units

import Mathlib.Topology.Separation.Hausdorff

public section

/- Projection of the actual compact positive-word closure onto the two
   visible oblique actions and the full tick. No inverse words are added. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation.Circles.Sync
  (Move)
open Butson.EightMoment.Rotation.Circles.Sync.External
  (Target)

variable {D : Type} [Group D] [TopologicalSpace D] {q : ℕ} [NeZero q]

/-- Couple a unit's reduced twist with its inverse residue on the Fourier clock. -/
@[expose] def generator (h : 8 ∣ q) (Ω : (ZMod 8)ˣ → D)
    (w : ↥(Set.univ : Set (ZMod q)ˣ)) : Track D q :=
  (Ω (ZMod.unitsMap h w.val),
    Multiplicative.ofAdd ⟨(↑(w.val⁻¹) : ZMod q).val,ZMod.val_lt _⟩)

theorem generator_tick (h : 8 ∣ q) (Ω : (ZMod 8)ˣ → D)
    (w : ↥(Set.univ : Set (ZMod q)ˣ)) :
    ((standard D q).tick (generator h Ω w)).val = (↑(w.val⁻¹) : ZMod q).val := rfl

variable [IsTopologicalGroup (Track D q)]
    (h : 8 ∣ q) (Ω : (ZMod 8)ˣ → D) (a b : D → Move)

/-- Observed pairs of actions and clock labels in the closure of the generator words. -/
def visible : Set (Target q) :=
  {p | ∃ x ∈ wordHull (generator h Ω),
    a x.1 = p.1 ∧ b x.1 = p.2.1 ∧ x.2.toAdd = p.2.2}

theorem mem_visible (f g : Move) (i : Fin q) :
    (f,g,i) ∈ visible h Ω a b ↔
      ∃ x ∈ wordHull (generator h Ω), a x.1 = f ∧ b x.1 = g ∧ x.2.toAdd = i := Iff.rfl

variable [CompactSpace (Track D q)]

theorem visible_zero (ca : Continuous a) (cb : Continuous b) :
    IsClosed {p : Move × Move | (p.1,p.2,(0 : Fin q)) ∈ visible h Ω a b} := by
  let Z : Set (Track D q) := {x | x.2.toAdd = 0}
  have z : IsClosed Z := ⟨(standard D q).open_tick {i | i ≠ 0}⟩
  let H := (wordHull (generator h Ω) : Set (Track D q)) ∩ Z
  have cH : IsCompact H := ((hull_closed (generator h Ω)).inter z).isCompact
  let d : Track D q → Move × Move := fun x => (a x.1,b x.1)
  have cd : Continuous d :=
    (ca.comp continuous_fst).prodMk (cb.comp continuous_fst)
  have e : {p : Move × Move | (p.1,p.2,(0 : Fin q)) ∈ visible h Ω a b} =
      d '' H := by
    apply Set.ext
    intro p
    change (p.1,p.2,(0 : Fin q)) ∈ visible h Ω a b ↔ _
    rw [mem_visible]
    constructor
    · rintro ⟨x,hx,ha,hb,ht⟩
      exact ⟨x,⟨hx,ht⟩,Prod.ext ha hb⟩
    · rintro ⟨x,⟨hx,ht⟩,e⟩
      exact ⟨x,hx,congrArg Prod.fst e,congrArg Prod.snd e,ht⟩
  rw [e]
  exact (cH.image cd).isClosed

end Butson.EightMoment.PeakBridge
end
