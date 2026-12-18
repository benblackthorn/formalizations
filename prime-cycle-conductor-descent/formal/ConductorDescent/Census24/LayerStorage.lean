module

public import ConductorDescent.Census24.LayerProposal

/-!
# Storing the two tables of a layer

Sixteen bits hold the estimate or the length of one parent segment. The remaining
places hold two frames. These packing choices affect only the
representation of proposed inputs.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- The active table, window tables and reference words. Each table holds
the count and a single integer with entries in increasing places. -/
abbrev LayerData := (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ

/-- Put a layer into packed form. -/
@[expose]
def compact (r : ℕ) (l : Layer) : LayerData :=
  let join (ps : Windows.Batch) := Id.run do
    let mut w := 0
    for (n,x,y) in ps.reverse do
      w := (w <<< (40*r+16)) + (x <<< (20*r+16)) + (y <<< 16) + n
    return (ps.length,w)
  (join (l.1.map Prod.swap),l.2.1.map join,l.2.2)

/-- Read the node count and packed entries as a list of numbered nodes. -/
@[expose]
def blockEntries (r : ℕ) (q : ℕ × ℕ) : Windows.Batch :=
  let mask := (1 <<< (20*r))-1
  (List.range q.1).map fun i =>
    let v := q.2 >>> ((40*r+16)*i)
    (v &&& 65535,(v >>> (20*r+16)) &&& mask,(v >>> 16) &&& mask)

/-- Read the layer with its active estimates first. -/
@[expose]
def unpackLayer (r : ℕ) (d : LayerData) : Layer :=
  ((blockEntries r d.1).map Prod.swap, d.2.1.map (blockEntries r), d.2.2)

end ConductorDescent.Census24
