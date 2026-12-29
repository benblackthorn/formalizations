module

public import Order25LinesFixedSplit
public import Order25RowOffsets
public import Mathlib.SetTheory.Cardinal.Finite

/-! Express a fixed-class count in terms of the induced linear action on phases. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Labels read W Q)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Order25.RowIncidence.Geometry.Offsets (Gauge Space descend descend_mk fixed)
open scoped Classical
attribute [local instance] offsetFinite

theorem mass_nat (g : Gamma) (L : Labels) :
    mass g L = Nat.card {z : Q (read L) // Returns g L z} := by
  unfold mass
  exact Nat.card_eq_fintype_card.symm

section

variable (g : Gamma) (L : Labels) (op : (F → W) →ₗ[F] (F → W))
  (ok : ∀ d, d ∈ Gauge L → op d ∈ Gauge L)
  (h : ∀ (d : F → W) (k s : F), (op d k).val s =
    (d (clock g k)).val (g.1 s) - (d (clock g k)).val (g.1 0))

include h in
theorem op_pack (X : Raw) : op (pack X) = pack (moveRaw g X) := by
  funext k
  apply Subtype.ext
  funext s
  exact (h (pack X) k s).trans (pulled_offset g X k s).symm

include h in
theorem descend_project (X : Raw) :
    descend L op ok (project (read L) X) =
      project (read L) (moveRaw g X) := by
  change descend L op ok ((Gauge L).mkQ (pack X)) = (Gauge L).mkQ (pack (moveRaw g X))
  rw [descend_mk,op_pack g op h X]

include h in
theorem returns_iff (z : Space L) :
    Returns g L z ↔ z ∈ fixed L (descend L op ok) := by
  change Returns g L z ↔ descend L op ok z = z
  constructor
  · intro r
    obtain ⟨X,hx⟩ := project_onto (read L) z
    rw [← hx,descend_project g L op ok h]
    exact (r X hx).trans hx.symm
  · intro r X hx
    rw [← descend_project g L op ok h,hx,r]

include h in
theorem mass_fixed :
    mass g L = Nat.card ↥(fixed L (descend L op ok)) := by
  rw [mass_nat]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.val,(returns_iff g L op ok h x.val).mp x.property⟩
    invFun := fun x => ⟨x.val,(returns_iff g L op ok h x.val).mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end

end LegendrePairs.Order25.Lines.Orbit
