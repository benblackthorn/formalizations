module

public import ConductorDescent.Statements.HeightData

/-!
# Chosen splittings and their slot labels
-/

public section

namespace ConductorDescent

universe u

namespace Slot

/-- The row index is false on the first row and true on the second. -/
@[expose]
def row {G : Type u} (P : OrderedRows G) (b : Bool) := if b then P.2 else P.1

/-- A chosen splitting of a list, recording the slot of each occurrence. -/
@[expose]
def Partition {h : ℕ} {X : Type u} (r : ℕ) (W : X → ℂ) (c : X → Fin h) : Prop :=
  ∃ a : Fin h → ℂ, (∀ i, ‖a i‖ = 1) ∧
    ∃ e : (Fin h × ↥(roots r)) ≃ X,
      ∀ i z, c (e (i, z)) = i ∧ W (e (i, z)) = a i * (z : ℂ)

/-- A slot for each occurrence in the two completed rows. -/
abbrev Book (G : Type u) (h : ℕ) := Bool → Option G → Fin h

/-- Slots at the nonidentity lags of the two rows, including both corrections. -/
abbrev LagBook (G : Type u) (h : ℕ) := G → (Option G ⊕ Option G) → Fin (2 * h)

/-- Completed rows in the alphabet, with both added units in slot zero. -/
@[expose]
def Recorded {G : Type u} {h : ℕ} [NeZero h] (k r : ℕ) (P : OrderedRows G)
    (C : Book G h) : Prop :=
  ∀ b, IsRow k (row P b) ∧ C b none = 0 ∧ Partition r (completedRow (row P b)) (C b)

/-- The chosen slots partition every corrected list at a nonidentity lag. -/
@[expose]
def RecordedLags {G : Type u} [Group G] {h : ℕ} (r : ℕ) (P : OrderedRows G)
    (L : LagBook G h) : Prop :=
  ∀ t, t ≠ 1 → Partition r (correctedList P.1 P.2 t) (L t)

/-- Coordinates on the two sets of h slots. -/
abbrev Values (h : ℕ) (R : Type) := Bool → Fin h → R

end Slot

end ConductorDescent
