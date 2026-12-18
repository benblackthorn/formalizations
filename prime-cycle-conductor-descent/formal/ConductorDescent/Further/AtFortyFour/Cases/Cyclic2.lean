module

public import ConductorDescent.Further.AtFortyFour.Lifts.Uniform

/-!
# The cyclic group, pattern 2

Indices refer to `Layouts`. The projection forces a common digit on each moving fibre.
-/

public section

namespace ConductorDescent.FortyFour.Lift

namespace Cyclic2

/-- Nine coordinates and reconstruction identities for the cyclic layout
with `F = 23` and `E = 03`. -/
def change : Change where
  forward :=
    [⟨8,4⟩, ⟨32,4⟩, ⟨128,4⟩, ⟨2,0⟩, ⟨0x4000,0⟩, ⟨4,0⟩, ⟨0x1000,0⟩, ⟨0x800000,0⟩,
     ⟨0x800000000,0⟩]
  inverse :=
    [⟨16,0⟩, ⟨64,0⟩, ⟨66,0⟩, ⟨28,2⟩, ⟨68,0⟩, ⟨64,4⟩, ⟨72,0⟩, ⟨24,0⟩, ⟨22,0⟩, ⟨18,12⟩, ⟨64,10⟩,
     ⟨128,0⟩, ⟨128,8⟩, ⟨32,0⟩, ⟨136,2⟩, ⟨142,0⟩, ⟨128,6⟩, ⟨34,12⟩, ⟨34,4⟩, ⟨38,0⟩, ⟨130,8⟩,
     ⟨44,2⟩, ⟨256,0⟩, ⟨264,0⟩, ⟨12,18⟩, ⟨258,8⟩, ⟨256,14⟩, ⟨262,0⟩, ⟨2,28⟩, ⟨10,20⟩, ⟨10,16⟩,
     ⟨264,2⟩, ⟨0,16⟩, ⟨2,44⟩, ⟨512,0⟩, ⟨512,2⟩, ⟨12,34⟩, ⟨512,4⟩, ⟨516,0⟩, ⟨512,8⟩, ⟨10,36⟩,
     ⟨4,40⟩, ⟨0,32⟩, ⟨522,0⟩]
  proof :=
    [⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0xe0d23c40a6,0x20c000a40⟩, ⟨0,0⟩, ⟨0x6162c80084,0x40c37cd22⟩, ⟨0,0⟩,
     ⟨0xa0388840d0,0x386560420⟩, ⟨0x2102290012,0xc2ac50cc44⟩, ⟨0xe51a2c41c4,0x2a4530c10⟩,
     ⟨0x23413c742,0x6142e80034⟩, ⟨0,0⟩, ⟨0x400e8201b0,0x2060200a44⟩, ⟨0,0⟩,
     ⟨0x650800832,0x806e47c0⟩, ⟨0x830a140690,0x4000428106⟩, ⟨0x878a304060,0x4000c40694⟩,
     ⟨0x90000640,0xe366a50994⟩, ⟨0x2030808910,0x41c07b4420⟩, ⟨0x24862800b4,0x4108438942⟩,
     ⟨0xe1181a8f00,0x6248400b4⟩, ⟨0x14110802,0xe44a6e00b0⟩, ⟨0,0⟩, ⟨0xe004aa0850,0x500686⟩,
     ⟨0x410c2b0b02,0x808492c4c071⟩, ⟨0xc404904966,0x1e2050200⟩, ⟨0x6108400000,0x90814cc2⟩,
     ⟨0x86c0100934,0x10ae08080⟩, ⟨0x86c41284f0,0x804018844b03⟩, ⟨0x8068210024,0x804406c28641⟩,
     ⟨0x208a2d0222,0x80c51412c545⟩, ⟨0x20a4408502,0x1a3f00a0⟩, ⟨0xe48c004620,0x800102d200d5⟩,
     ⟨0x800628184246,0xe002420d11⟩, ⟨0,0⟩, ⟨0xa750274400,0x400e500352⟩,
     ⟨0x80444ce88010,0x22821301c1⟩, ⟨0x626c8c0,0xa6b0090412⟩, ⟨0xc4e424c9c0,0x2212430402⟩,
     ⟨0x2002c14194,0x8670140e02⟩, ⟨0x8022c05c08c4,0xc03e010103⟩, ⟨0x808210400000,0x4068e4573⟩,
     ⟨0x802048614296,0x46821c8521⟩, ⟨0x6306882c4,0x4c924130⟩]

theorem valid : ∀ i : Fin 44, change.agrees true
    (marks 2) i.val := by
  decide +kernel

/-- A nonzero constant obtained by combining the terminal equations. -/
def terminal1 : Step where
  extra := 0
  proof :=
    [⟨0x610,0x20049a0⟩]
  keep :=
    []

theorem terminal1_ok : terminal1.check
    (squares change true true (marks 2))
    Grid.start := by
  decide +kernel

theorem stop {h : Board} (eq : Rules true true (marks 2) h) :
    False := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance terminal1_ok hz h0
  exact Grid.empty h1 rfl

/-- Six projected tests force all five variation coordinates to vanish. -/
def projected1 : Step where
  extra := 5
  proof :=
    [⟨0xc10,0x42e0⟩, ⟨0,2⟩, ⟨544,208⟩, ⟨82,0x620⟩, ⟨0,0x800000000001⟩, ⟨1,0⟩]
  keep :=
    [0]

theorem projected1_ok : projected1.check
    (squares change true false (marks 2))
    Grid.start := by
  decide +kernel

theorem uniform {h : Board} (eq : Rules true false (marks 2) h) :
    Uniform (marks 2) h := by
  have hz := satisfies change valid eq
  have h0 : ∃ i, Grid.start.holds (change.params h) i :=
    ⟨0,Grid.initial (change.param_zero h)⟩
  have h1 := Step.advance projected1_ok hz h0
  exact uniform_of_flat (d := 5) valid eq (by decide +kernel) h1 (by decide +kernel)

end Cyclic2

end ConductorDescent.FortyFour.Lift
