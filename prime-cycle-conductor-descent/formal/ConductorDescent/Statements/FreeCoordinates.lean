module

public import ConductorDescent.Statements.SlotRecords
public import ConductorDescent.Statements.PrimaryFamilies

/-!
# Independent monomial changes of row phases
-/

public section

namespace ConductorDescent

universe u

namespace Slot

variable {G : Type u} [Group G] {h : ℕ} [NeZero h]

/-- The ordered slots of each corrected product. A correction uses
the same slot twice and hence has incidence zero. -/
@[expose]
def stepEdge (C : Book G h) (t : G) (i : Option G ⊕ Option G) : Incidence h :=
  let e := fun (b : Bool) (x : Option G) => (b, C b x, C b (x.map fun j => j * t))
  i.elim (e false) (e true)

/-- Exponents of the continuous monomials. The two marks stay fixed.
All differences in one lag cycle must have the same height. -/
@[expose]
def Free (C : Book G h) (L : LagBook G h) (x : Values h ℤ) : Prop :=
  (∀ b, x b 0 = 0) ∧
    ∀ t : G, t ≠ 1 → ∀ i j, L t i = L t j →
      incidenceValue x (stepEdge C t i) = incidenceValue x (stepEdge C t j)

/-- A basis of the integer kernel, allowing the empty basis. -/
@[expose]
def FreeBasis {s : ℕ} (C : Book G h) (L : LagBook G h) (X : Fin s → Values h ℤ) : Prop :=
  (∀ i, Free C L (X i)) ∧
    ∀ x, Free C L x → ∃! u : Fin s → ℤ, ∀ b j, x b j = ∑ i, u i * X i b j

/-- The parameters multiply whole slots with exponents given by the basis. -/
@[expose]
noncomputable def vary {s : ℕ} (C : Book G h) (P : OrderedRows G)
    (X : Fin s → Values h ℤ) (z : Fin s → ℂ) : OrderedRows G :=
  monomialPair P (fun j i => X i false (C false (some j)))
    (fun j i => X i true (C true (some j))) z

end Slot

open Slot

/-- Varying all free coordinates independently preserves both row sums and
every lag equation. Parameters can be recovered from the actual entries. -/
@[expose]
def FreeParameters : Prop :=
  ∀ (k r h : ℕ) [NeZero h] (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → 1 < Fintype.card G → Fintype.card G + 1 = h * r →
    ∀ (P : OrderedRows G) (C : Book G h) (L : LagBook G h),
      Recorded k r P C → RecordedLags r P L →
      (∃ (s : ℕ) (X : Fin s → Values h ℤ), FreeBasis C L X) ∧
      ∀ (s : ℕ) (X : Fin s → Values h ℤ), FreeBasis C L X →
        let U := {z : Fin s → ℂ | ∀ j, ‖z j‖ = 1}
        let Y := vary C P X
        Y (fun _ => 1) = P ∧ Set.InjOn Y U ∧ (∀ z ∈ U, UnitSolution (Y z)) ∧
        ∀ z ∈ U, ∀ t : G, t ≠ 1 → ∀ j : Fin (2 * h), ∃ w : ℂ, ‖w‖ = 1 ∧
          ∀ i, L t i = j →
            correctedList (Y z).1 (Y z).2 t i = w * correctedList P.1 P.2 t i

end ConductorDescent
