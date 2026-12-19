module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalSoupFast

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely, given a soup satisfying `SmallB` and `FastB`,
there are input bits (encoding local challenge tables for this soup) such that the host
has the same value plus one, with the soup run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

/-- A local tensor input consisting of a header and its incident cable words. -/
abbrev Invoc := s.Header × s.Cables

/-- The bit word codec for processor identifiers in `s.pid`. -/
abbrev pidCodec : Codec s.pid := word _
/-- The binary codec for pin indices in the finite type `s.Pin`. -/
abbrev pinCodec : Codec s.Pin := fin _
/-- The product codec for the processor identifier, input bit, and pin in a header. -/
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
/-- The codec for the family of cable words indexed by incident direction. -/
abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
/-- The product codec that combines the header codec and the cable family codec. -/
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
@[expose]
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run

end Host

/-- Diagonalizing host specification. -/
@[expose]
def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
