module

public import ConductorDescent.Statements.Boundary
public import ConductorDescent.Statements.Cycles

/-!
# Two moving cycles and the lag test at order `4p - 1`

Each completed row has four cycles. The added occurrence is in the marked cycle,
at height zero. A pattern permits independent changes of sign on the two rows
before testing. The lag test uses the resulting signed heights.
-/

public section

namespace ConductorDescent

universe u

/-- An ordered pair of complex rows on the same set of sites. -/
abbrev OrderedRows (G : Type u) := (G → ℂ) × (G → ℂ)

/-- One integer height for each actual site of each row. -/
abbrev SiteHeights (G : Type u) := (G → ℤ) × (G → ℤ)

/-- The completed row has one cycle of height zero containing the added `1`
and three other cycles with heights `a`. Each uses every `p`th root once.
The cycle indexed by `none` contains the occurrence indexed by `none`. -/
@[expose]
def CycleHeights {G : Type u} (p : ℕ) (W : G → ℂ) (u : G → ℤ) (a : Fin 3 → ℤ) : Prop :=
  ∃ e : (Option (Fin 3) × ↥(roots p)) ≃ Option G, (e.symm none).1 = none ∧
    ∀ i z, completedRow W (e (i, z)) = (z : ℂ) ∧ (e (i, z)).elim 0 u = i.elim 0 a

/-- Permute a triple and optionally reverse all three signs together. -/
@[expose]
def MatchesTriple (a x : Fin 3 → ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), a = x ∘ σ ∨ a = -(x ∘ σ)

/-- Two full cycles move together on each row. Either row may be reversed. -/
@[expose]
def HeightPattern (a b : Fin 3 → ℤ) : Prop :=
  MatchesTriple a ![1,1,0] ∧ MatchesTriple b ![1,1,0]

/-- Two of the four heights on a row differ by one. The mark has height zero. -/
@[expose]
def AdjacentHeights (a : Fin 3 → ℤ) : Prop :=
  ∃ i j : Option (Fin 3), i.elim 0 a - j.elim 0 a = 1

/-- At each occurrence of the corrected list, subtract the second height from
the first. Each of the two corrections has difference zero. -/
@[expose]
def heightDifference {G : Type u} [Group G] (U : SiteHeights G) (t : G) :
    Option G ⊕ Option G → ℤ :=
  Sum.elim (fun i => i.elim 0 (fun x => U.1 x - U.1 (x * t)))
    (fun i => i.elim 0 (fun x => U.2 x - U.2 (x * t)))

/-- Count occurrences of the root `w` at height difference `d` in one corrected list. -/
@[expose]
noncomputable def heightCount {G : Type u} [Group G] [Fintype G] (P : OrderedRows G)
    (U : SiteHeights G) (t : G) (d : ℤ) (w : ℂ) : ℕ :=
  (Finset.univ.filter fun i =>
    heightDifference U t i = d ∧ correctedList P.1 P.2 t i = w).card

/-- Test a starting pair with two height functions, counting it only once
regardless of its partitions. The rule selects which triples to test.
At each nonidentity lag and each difference all roots must occur equally often. -/
@[expose]
def testedAssignments (p : ℕ) (G : Type u) [Group G] [Fintype G]
    (rule : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) : Set (OrderedRows G × SiteHeights G) :=
  {s | s.1 ∈ normalizedPairs p G ∧
    (∃ a b, CycleHeights p s.1.1 s.2.1 a ∧ CycleHeights p s.1.2 s.2.2 b ∧ rule a b) ∧
    ∀ t : G, t ≠ 1 → ∀ d : ℤ, ∀ w ∈ roots p, ∀ v ∈ roots p,
      heightCount s.1 s.2 t d w = heightCount s.1 s.2 t d v}

/-- The assignments used to count circles at the four-cycle endpoint. -/
@[expose]
def successfulAssignments (p : ℕ) (G : Type u) [Group G] [Fintype G] :=
  testedAssignments p G HeightPattern

/-- Multiply each entry of integer height `u` by `z ^ u`, using one common parameter. -/
@[expose]
noncomputable def rephase {G : Type u} (P : OrderedRows G) (U : SiteHeights G)
    (z : ℂ) : OrderedRows G :=
  (fun x => P.1 x * z ^ U.1 x, fun x => P.2 x * z ^ U.2 x)

/-- Rephasing preserves every pooled right autocorrelation for every unit parameter. -/
@[expose]
def PreservesPooledLags {G : Type u} [Group G] [Fintype G] (P : OrderedRows G)
    (U : SiteHeights G) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ t : G,
    autocorrelation (rephase P U z).1 t + autocorrelation (rephase P U z).2 t =
      autocorrelation P.1 t + autocorrelation P.2 t

end ConductorDescent
