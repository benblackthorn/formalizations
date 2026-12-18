module

public import ConductorDescent.NineMotion.Middle.Fragments

/-!
# Proposing a catalogue address for each remaining point

Read the steps and skew to get the 28 shifted entries.
Look up the largest dilation in the list. A viable point
must pass the direct check of that lookup.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- A split interval packet and the packed catalogue hints for its unresolved points. -/
abbrev Report := Fragments × Nat

/-- Propose a catalogue index and a maximizing dilation for each unresolved point. -/
@[expose] def report (split : Packet → Fragments) (entries : List Nat) (p : Packet) :
    Report := Id.run do
  let list := entries.toArray.map (· >>> 5)
  let mut hints := 0
  for (_,t,u) in p.2.2.2.2.2.2.reverse do
    let mut row := Array.replicate 29 0
    for a in [:14] do
      let s := (u >>> (3*(13-a))) &&& 7
      let k := (t >>> (2*((a+13)%14))) &&& 3
      row := row.setIfInBounds (a+1) (s+(k-1))
      row := row.setIfInBounds (28-a) (s+(1-k))
    let mut best := 0
    let mut code := 0
    for d in [1:29] do
      let mut y := 0
      for i in [1:29] do
        y := y ||| (row.getD i 0 <<< (3*((i*d)%29-1)))
      if y > best then
        best := y
        code := d
    let index := list.idxOf best
    hints := (hints <<< 12) ||| (29*index+code)
  return (split p,hints)

end ConductorDescent.NineMotion.Middle.Search
