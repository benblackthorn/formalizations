module

public import ConductorDescent.NineMotion.Middle.Suggest
import Mathlib.Util.TermReduce

/-!
# The proposed intervals for zero skew

Compute the search once and split it into blocks. Only this
one key needs subdivision. The compact exception column has
an 18-bit position, a 28-bit key and a 42-bit endpoint.

The proofs read these columns with `delta%`, as they do the key list.
Keep the large numerals out of the generated C code.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Search

/-- Row count, five packed columns and the packed exceptions for zero skew. -/
abbrev Cache := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Proposed interval data for the zero skew key, with 88 bits per exception. -/
@[expose] noncomputable def cache : Cache := eval% (Id.run do
  let (n,t,u,w,x,y,es) := (delta% propose) (delta% menu) (delta% fans) 0 1
  let mut out := 0
  for (j,k,a) in es do
    out := (out <<< 88) ||| j ||| (k <<< 18) ||| (a <<< 46)
  return (n,t,u,w,x,y,out))

/-- Extract consecutive rows and rebase the positions of their exceptions. -/
@[expose] def window (data : Cache) (first length : Nat) : Packet := Id.run do
  let (n,t,u,w,x,y,notes) := data
  let len := min length (n-first)
  let part := fun z : Nat => (z >>> (48*first)) &&& ((1 <<< (48*len))-1)
  let mut v := notes
  let mut es := []
  for _ in [:(notes.log2/88+1)] do
    let atRow := v &&& (2^18-1)
    if first ≤ atRow && atRow < first+len then
      es := (atRow-first,(v >>> 18) &&& (2^28-1),(v >>> 46) &&& (2^42-1)) :: es
    v := v >>> 88
  return (len,part t,part u,part w,part x,part y,es)

end ConductorDescent.NineMotion.Middle.Search
