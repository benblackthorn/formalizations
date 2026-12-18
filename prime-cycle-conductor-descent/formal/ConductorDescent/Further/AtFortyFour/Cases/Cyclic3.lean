module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# The cyclic group, pattern 3

Indices refer to `Layouts`. The projection forces a common digit on each moving fibre.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Cyclic3

/-- Fourteen coordinates and reconstruction identities for the cyclic layout with `F = 23` and
`E = 02`. -/
def change : Change where
  forward :=
    [⟨8,4⟩, ⟨32,4⟩, ⟨64,4⟩, ⟨128,4⟩, ⟨0x2000,0x1000⟩, ⟨0x8000,0x1000⟩, ⟨0x10000,0x1000⟩,
     ⟨0x20000,0x1000⟩, ⟨2,0⟩, ⟨0x4000,0⟩, ⟨4,0⟩, ⟨0x1000,0⟩, ⟨0x1000000,0⟩, ⟨0x400000000,0⟩]
  inverse :=
    [⟨512,0⟩, ⟨0x800,0⟩, ⟨0x802,0⟩, ⟨532,2⟩, ⟨0x804,0⟩, ⟨0x808,0⟩, ⟨0x810,0⟩, ⟨528,12⟩,
     ⟨522,4⟩, ⟨518,24⟩, ⟨0x800,30⟩, ⟨0x1000,0⟩, ⟨0x1020,0⟩, ⟨1024,0⟩, ⟨0x1040,0⟩, ⟨0x1080,0⟩,
     ⟨0x1100,0⟩, ⟨0x460,128⟩, ⟨0x4c0,288⟩, ⟨0x500,160⟩, ⟨0x1000,480⟩, ⟨0x420,320⟩, ⟨0,512⟩,
     ⟨0x2000,0⟩, ⟨0x2000,2⟩, ⟨2,532⟩, ⟨0x2000,4⟩, ⟨0x2000,8⟩, ⟨0x2000,16⟩, ⟨12,528⟩, ⟨4,522⟩,
     ⟨24,518⟩, ⟨0x201e,0⟩, ⟨0x4000,0⟩, ⟨0x4000,32⟩, ⟨0,1024⟩, ⟨0x4000,64⟩, ⟨0x4000,128⟩,
     ⟨0x4000,256⟩, ⟨128,0x460⟩, ⟨288,0x4c0⟩, ⟨160,0x500⟩, ⟨0x41e0,0⟩, ⟨320,0x420⟩]
  proof :=
    [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0x8b04,0x2a00c590072⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x34500044,0x260002c4ab2⟩, ⟨0x600c53c1c0,0x280622⟩, ⟨0x801c92c0b2,0x26020600f00⟩,
     ⟨0x4010c000a0,0x28000364d16⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩,
     ⟨0x400c74c2c4,0x8010010c20⟩, ⟨0x200c710030,0x2c010024b06⟩, ⟨0xc000300474,0x348b4980⟩,
     ⟨0x28000364d12,0x4010c000a0⟩, ⟨0x20008062,0x2a00c590a80⟩, ⟨0x2001c344230,0x8000208909c7⟩,
     ⟨0,0⟩, ⟨0x41809d2,0x18e74624⟩, ⟨0x2a000d94362,0x804014008c85⟩, ⟨0x1cc30002,0x1847f4⟩,
     ⟨0x4184dd0,0x38240220⟩, ⟨0x28180220,0x140045d4⟩, ⟨0x10da4180,0x82802c008e65⟩,
     ⟨0x286803c0,0x82e00401c433⟩, ⟨0x8028b90814,0x8020000004e1⟩, ⟨0x280042c4934,0x4000920282⟩,
     ⟨0,0⟩, ⟨0xe74e22,0x4180000⟩, ⟨0x804000000014,0x8804fc3⟩, ⟨0x1c184402,0x20c303f0⟩,
     ⟨0x2c240804,0x101843f2⟩, ⟨0x300043f0,0xc180c04⟩, ⟨0x8020300100a4,0x28000824f01⟩,
     ⟨0x804008104862,0x2a030210281⟩, ⟨0x820008400870,0x2034a08505⟩,
     ⟨0x4010920460,0x280282c4884⟩, ⟨0x80a03cc00a24,0x2dc1d1⟩]

theorem valid : ∀ i : Fin 44, change.agrees true
    (marks 3) i.val := by
  decide +kernel

/-- The first eight coordinates leave 80 prefixes in the terminal test. -/
def terminal1 : Step where
  extra := 8
  proof :=
    [⟨544,210⟩, ⟨0x820,402⟩, ⟨0,0x480⟩, ⟨32,464⟩, ⟨0,2⟩]
  keep :=
    [256, 269, 282, 321, 351, 378, 433, 442, 461, 479, 499, 512, 525, 564, 595, 604, 623, 641,
     675, 702, 837, 864, 903, 915, 927, 963, 983, 991, 1056, 1059, 1551, 1563, 1575, 1611,
     1647, 1674, 1955, 1963, 2109, 2112, 2191, 2195, 2197, 2207, 2273, 2275, 2475, 2493, 2556,
     2574, 2927, 2935, 3002, 3004, 3162, 3165, 3675, 3676, 3705, 3707, 4378, 4382, 4384, 4394,
     4541, 4543, 4905, 4923, 5067, 5085, 5133, 5134, 5163, 5165, 5843, 5851, 5999, 6001, 6321,
     6324]

theorem terminal1_ok : terminal1.check
    (squares change true true (marks 3))
    Grid.start := by
  decide +kernel

/-- Four further coordinates exclude every remaining terminal prefix. -/
def terminal2 : Step where
  extra := 4
  proof :=
    [⟨0x14000000,0x8000000⟩, ⟨0x8000000,0⟩, ⟨1,0⟩, ⟨0x28000000,0x4000000⟩]
  keep :=
    []

theorem terminal2_ok : terminal2.check
    (squares change true true (marks 3))
    (terminal1.output Grid.start) := by
  decide +kernel

theorem stop {h : Board} (eq : Rules true true (marks 3) h) :
    False := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance terminal1_ok hz h0
  have h2 := Step.advance terminal2_ok hz h1
  exact Grid.empty h2 rfl

/-- Nine projected tests leave only zero on the ten variation coordinates. -/
def projected1 : Step where
  extra := 10
  proof :=
    [⟨544,210⟩, ⟨0x820,402⟩, ⟨0,0x800000000001⟩, ⟨0x1000000000002,0⟩, ⟨0x14000000,0x8000000⟩,
     ⟨0,0x480⟩, ⟨32,464⟩, ⟨0x8000000,0⟩, ⟨1,0⟩]
  keep :=
    [0]

theorem projected1_ok : projected1.check
    (squares change true false (marks 3))
    Grid.start := by
  decide +kernel

theorem uniform {h : Board} (eq : Rules true false (marks 3) h) :
    Uniform (marks 3) h := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance projected1_ok hz h0
  exact uniform_of_flat (d := 10) valid eq (by decide +kernel) h1 (by decide +kernel)

end Cyclic3

end ConductorDescent.FortyFour.Lift
