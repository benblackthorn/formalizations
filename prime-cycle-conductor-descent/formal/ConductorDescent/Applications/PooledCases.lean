module

public import ConductorDescent.Applications.PooledEdges

/-!
# The four surviving support patterns

The first two tests prescribe both six-slot multisets. The third
and fourth use only supports. Every representative allows exchange
of the rows and independent sign changes of the two lists of labels.
-/

public section

namespace ConductorDescent.Pooled

open Plane (unionList)

/-- Negate all digits modulo twenty-five. -/
@[expose]
def reverseSigns (L : List ℕ) : List ℕ := L.map fun i => (25 - i) % 25

/-- Incorrect support, or only a single slot at a prescribed double. -/
@[expose]
def wrong (x : List ℕ) (r : ℕ) (L : List ℕ) (i : ℕ) : ℕ :=
  if i ∈ L then omitBits (all x) (present x r i) |||
    (if 1 < L.count i then once x r i else 0)
  else present x r i

/-- A list as prescribed. -/
@[expose]
def direct (x : List ℕ) (r : ℕ) (L : List ℕ) : ℕ :=
  omitBits (all x) (unionList (wrong x r L) (signed x))

/-- Either choice of sign. -/
@[expose]
def oriented (x : List ℕ) (r : ℕ) (L : List ℕ) : ℕ :=
  direct x r L ||| direct x r (reverseSigns L)

/-- Either order of the two rows. -/
@[expose]
def matched (x L R : List ℕ) : ℕ :=
  (oriented x 0 L &&& oriented x 1 R) ||| (oriented x 1 L &&& oriented x 0 R)

/-- The isolated patterns to be handled with the original pair equations. -/
@[expose]
def exceptions (x : List ℕ) : ℕ :=
  if x = [1, 3, 7, 10] then matched x [0, 1, 3, 7, 22, 24] [0, 1, 7, 15, 15, 18]
  else if x = [1, 3, 6, 8] then matched x [0, 0, 1, 3, 8, 19] [0, 1, 3, 6, 8, 17]
  else if x = [1, 3, 5, 6, 11] then matched x [0, 1, 5, 6, 22] [0, 3, 11, 14, 19, 20]
  else if x = [1, 2, 7, 11] then matched x [0, 1, 2, 23, 24] [0, 7, 11, 14, 18]
  else 0

/-- Every survivor belongs to a listed family. -/
@[expose]
def check (x : List ℕ) : Bool := omitBits (candidates x) (exceptions x) == 0

end ConductorDescent.Pooled
