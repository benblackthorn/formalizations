module

public import ConductorDescent.Statements.HeightData

/-!
# Counting lifts on circles at order `4p - 1`

A circle is a set of ordered pairs indexed by complex phases of modulus one.
The collection depends only on the alphabet size and the time group. No time or alphabet
symmetry is factored out. The counts allow the collection to be empty.
-/

public section

namespace ConductorDescent

universe u

/-- The set traced by one choice of starting pair and heights. -/
@[expose]
noncomputable def circle {G : Type u} (P : OrderedRows G) (U : SiteHeights G) :
    Set (OrderedRows G) :=
  rephase P U '' {z : ℂ | ‖z‖ = 1}

/-- All distinct circles as sets. The paper denotes their number by `bₚ(G)`. -/
@[expose]
noncomputable def circles (p : ℕ) (G : Type u) [Group G] [Fintype G] : Set (Set (OrderedRows G)) :=
  (fun s : OrderedRows G × SiteHeights G => circle s.1 s.2) '' successfulAssignments p G

end ConductorDescent
