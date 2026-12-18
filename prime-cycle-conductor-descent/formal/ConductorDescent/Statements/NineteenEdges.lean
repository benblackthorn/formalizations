module

public import ConductorDescent.Statements.NineteenSplittings

/-!
# The twelve unordered edges of two rows of four pentagons

The map z ↦ z⁵ identifies the quotient by the fifth roots with its image.
We count inverse classes as sets of two directed labels. The exceptional
labels in (24.2) are tested against cycles in the chosen splittings.
-/

public section

namespace ConductorDescent.Statements

open ConductorDescent.Boundary (rowBag cycleBag)

namespace Order19

open scoped Classical

/-- Independent enumerations of the two completed rows by four pentagons. -/
structure Display (A B : Row) where
  /-- One phase for each block in each row. -/
  c : Bool → Fin 4 → ℂ
  /-- The fifth-root letter within the block specifies the occurrence. -/
  e : Bool → (Fin 4 × ↥(roots 5)) ≃ Option Time
  /-- Every phase has modulus one. -/
  unit : ∀ b i, ‖c b i‖ = 1
  /-- Each occurrence has its block phase times the indicated fifth root. -/
  entry : ∀ b i z, completedRow (if b then B else A) (e b (i, z)) = c b i * (z : ℂ)

/-- A directed edge specifies the row, the source block and the target block. -/
abbrev Edge := Bool × Fin 4 × Fin 4

/-- The 24 directed edges, excluding loops. -/
@[expose]
def edges : Finset Edge := Finset.univ ×ˢ Finset.univ.offDiag

/-- The label of a directed block pair, written multiplicatively. -/
@[expose]
noncomputable def label {A B : Row} (H : Display A B) (e : Edge) : ℂ :=
  H.c e.1 e.2.1 ^ 5 * star (H.c e.1 e.2.2 ^ 5)

/-- Number of actual crossings along the specified edge at right lag t. -/
@[expose]
noncomputable def crossings {A B : Row} (H : Display A B) (e : Edge) (t : Time) : ℕ :=
  (Finset.univ.filter fun x : Time =>
    ((H.e e.1).symm (some x)).1 = e.2.1 ∧
    ((H.e e.1).symm (some (x * t))).1 = e.2.2).card

/-- Some lag list contains a cycle of length `q` at least eleven. -/
@[expose]
def LongPrime (R : Lags) (q : ℕ) : Prop := 11 ≤ q ∧ ∃ t, 0 < number q (R t)

/-- A directed nonidentity label on the q-subgroup supplied by a single edge
and unused, in either direction, by every other prime above five. -/
@[expose]
def Single {A B : Row} (H : Display A B) (R : Lags) (q : ℕ) (e : Edge) : Prop :=
  let z := label H e
  e ∈ edges ∧ z ≠ 1 ∧ z ^ q = 1 ∧
    (∀ f ∈ edges, label H f = z → f = e) ∧
    ∀ t, ∀ c ∈ R t, 5 < c.1 → c.1 ≠ q →
      ∀ w ∈ cycleBag c.1 c.2, w ^ 5 ≠ z ∧ w ^ 5 ≠ star z

/-- Count qualifying inverse classes without counting the two directions twice. -/
@[expose]
noncomputable def singleClasses {A B : Row} (H : Display A B) (R : Lags) (q : ℕ) :
    Finset (Finset ℂ) :=
  (edges.filter (Single H R q)).image fun e => {label H e, star (label H e)}

/-- Number of pentagons carrying the indicated directed label. -/
@[expose]
noncomputable def pentagonsAt (L : List CycleData) (z : ℂ) : ℕ :=
  L.countP fun c => decide (c.1 = 5 ∧ c.2 ^ 5 = z)

/-- A cycle above five uses its subgroup in the quotient precisely when all
its projected letters belong to that subgroup. -/
@[expose]
def SubgroupCycle (c : CycleData) : Prop := ∀ w ∈ cycleBag c.1 c.2, (w ^ 5) ^ c.1 = 1

/-- The number of directed edges carrying a nonidentity label on the q-subgroup. -/
@[expose]
noncomputable def directedOn {A B : Row} (H : Display A B) (q : ℕ) : ℕ :=
  (edges.filter fun e => label H e ≠ 1 ∧ label H e ^ q = 1).card

/-- Directed overlap of two sets of physical sites. -/
@[expose]
def overlap (U V : Finset Time) (t : Time) : ℕ := (U.filter fun x => x * t ∈ V).card

end Order19

open Order19
open scoped Classical

/-- A four-set has nonvanishing Fourier transform and cancels from all the
overlaps. Two disjoint five-sets cannot have inverse-symmetric overlaps modulo five. -/
@[expose]
def BlockOverlapsAtNineteen : Prop :=
  (∀ U : Finset Time, U.card = 4 →
    (∀ χ : Time →* ℂ, ∑ x ∈ U, χ x ≠ 0) ∧
    ∀ V W : Finset Time, (∀ t, overlap U V t = overlap U W t) → V = W) ∧
  ∀ U V : Finset Time, U.card = 5 → V.card = 5 → Disjoint U V →
    ¬ ∀ t, overlap U V t⁻¹ % 5 = overlap U V t % 5

/-- At most 25 directed labels occur. A prime at least eleven requires another
prime above five at the same lag and uses its own subgroup in the quotient. -/
@[expose]
def LongCycleLabelsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R →
      (insert 1 (edges.image (label H))).card ≤ 25 ∧
      (∀ t, ∀ w ∈ rowBag (correctedList A B t), w ^ 5 ∈ insert 1 (edges.image (label H))) ∧
      ∀ t, ∀ c ∈ R t, 11 ≤ c.1 →
        (∃ d ∈ R t, 5 < d.1 ∧ d.1 ≠ c.1) ∧
        (fun w : ℂ => w ^ 5) '' {w | w ∈ cycleBag c.1 c.2} = roots c.1

/-- The exact count in (24.2) and its consequences. Each qualifying edge meets
the marked block, and at most two inverse classes qualify for the same q. -/
@[expose]
def SingleEdgeCountsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      (∀ t, number q (R t⁻¹) = number q (R t)) ∧
      (∀ e, Single H R q e →
        (∀ t, crossings H e t = number q (R t) + 5 * pentagonsAt (R t) (label H e)) ∧
        (((H.e e.1).symm none).1 = e.2.1 ∨ ((H.e e.1).symm none).1 = e.2.2) ∧
        ∀ t, pentagonsAt (R t) (label H e) = 0) ∧
      (singleClasses H R q).card ≤ 2

/-- The label count forces at least three qualifying classes. The two bounds on
the directed edge count are twice the bounds seven and six on unordered edges. -/
@[expose]
def ForcedEdgesAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      let allBase := ∀ t, ∀ c ∈ R t, 5 < c.1 → SubgroupCycle c
      (allBase → directedOn H q ≤ 14) ∧ (¬ allBase → directedOn H q ≤ 12) ∧
      3 ≤ (singleClasses H R q).card

/-- If both rows of a Legendre pair have type J, every prime splitting at a
nonzero lag has eight pentagons or one pentagon and five heptagons. -/
@[expose]
def TwoLagPartitionsAtNineteen : Prop :=
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    J A → J B → ∀ t : Time, t ≠ 1 → ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
      (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5] ∨ (L.map Prod.fst).Perm [5,7,7,7,7,7]

end ConductorDescent.Statements
