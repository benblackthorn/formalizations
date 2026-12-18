module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rotation of the free phases
-/

public section

namespace ConductorDescent

universe u

variable {G : Type u}

/-- The alphabet `μₖ` of complex `k`th roots of unity. -/
@[expose]
def roots (k : ℕ) : Set ℂ := {z | z ^ k = 1}

/-- A row over `μₖ` takes all its values in that alphabet. -/
@[expose]
def IsRow (k : ℕ) (W : G → ℂ) : Prop := ∀ x, W x ∈ roots k

/-- The sum of the entries of a row. -/
@[expose]
noncomputable def rowSum [Fintype G] (W : G → ℂ) : ℂ := ∑ x, W x

/-- The autocorrelation at right lag `t`, conjugating the entry at `x * t`. -/
@[expose]
noncomputable def autocorrelation [Group G] [Fintype G] (W : G → ℂ) (t : G) : ℂ :=
  ∑ x, W x * star (W (x * t))

end ConductorDescent

namespace ConductorDescent

universe u

/-- Adjoin one occurrence of `1` to the row, at the new index `none`. -/
@[expose]
def completedRow {G : Type u} (W : G → ℂ) : Option G → ℂ :=
  fun x => x.elim 1 W

/-- Pool the two rows' products at right lag `t`, adjoining two occurrences of `1`. -/
@[expose]
def correctedList {G : Type u} [Group G] (A B : G → ℂ) (t : G) :
    Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow fun x => A x * star (A (x * t)))
    (completedRow fun x => B x * star (B (x * t)))

end ConductorDescent

namespace ConductorDescent

universe u

/-- An ordered pair of complex rows on the same set of sites. -/
abbrev OrderedRows (G : Type u) := (G → ℂ) × (G → ℂ)

end ConductorDescent

namespace ConductorDescent

/-- An ordered choice of two coordinates in one row, allowing repetitions. -/
abbrev Incidence (h : ℕ) := Bool × Fin h × Fin h

/-- The incidence evaluated at the coordinates of the two rows. -/
@[expose]
def incidenceValue {h : ℕ} (x : Bool → Fin h → ℤ) (e : Incidence h) : ℤ :=
  x e.1 e.2.1 - x e.1 e.2.2

end ConductorDescent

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

namespace ConductorDescent

universe u

/-- A normalized pair with arbitrary entries on the unit circle.
The two corrections at each nonidentity lag make the sum zero. -/
@[expose]
def UnitSolution {G : Type u} [Group G] [Fintype G]
    (P : (G → ℂ) × (G → ℂ)) : Prop :=
  (∀ x, ‖P.1 x‖ = 1 ∧ ‖P.2 x‖ = 1) ∧ rowSum P.1 = -1 ∧ rowSum P.2 = -1 ∧
  ∀ t : G, t ≠ 1 → autocorrelation P.1 t + autocorrelation P.2 t + 1 + 1 = 0

/-- Multiply every entry of each row by a monomial in the parameters. -/
@[expose]
noncomputable def monomialPair {G : Type u} {s : ℕ} (P : (G → ℂ) × (G → ℂ))
    (A B : G → Fin s → ℤ) (z : Fin s → ℂ) : (G → ℂ) × (G → ℂ) :=
  (fun x => P.1 x * ∏ j, z j ^ A x j, fun x => P.2 x * ∏ j, z j ^ B x j)

end ConductorDescent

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
theorem free_parameters :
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
            correctedList (Y z).1 (Y z).2 t i = w * correctedList P.1 P.2 t i := by
  sorry

end ConductorDescent
