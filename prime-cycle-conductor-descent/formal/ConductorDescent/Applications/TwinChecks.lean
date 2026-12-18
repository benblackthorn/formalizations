module

public import ConductorDescent.Applications.TwinData
public import ConductorDescent.Applications.TripleColumns

/-!
# Membership and order for the proposed triples

The second and third sets record multiplicities one and two.
Use the size of the second set as the primary sorting key.
Recompute its contribution and twice the third contribution
in the skew equation.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- The ten sites. -/
@[expose]
def ten (i : ℕ) := field i

/-- The sites occurring once. -/
@[expose]
def once (i : ℕ) := field (29 + i)

/-- The sites occurring twice. -/
@[expose]
def twiceSites (i : ℕ) := field (58 + i)

/-- Exact cardinalities of the two site masks. -/
@[expose]
def sizes (d : ℕ) : ℕ :=
  OddCatalog.walk 30 once (fun _ => 1) 29 (9 - 2 * d) &&&
    OddCatalog.walk 30 twiceSites (fun _ => 1) 29 d

/-- Mark any intersection among two of the sets. -/
@[expose]
def collisions : ℕ :=
  Plane.anyBit (fun i => (ten i &&& (once i ||| twiceSites i)) ||| (once i &&& twiceSites i)) 29

/-- Sort by the odd size of the simple mask, then by membership. -/
@[expose]
def tag (j : ℕ) : ℕ :=
  if j < 87 then field j else OddCatalog.walk 30 once (fun _ => 1) 29 (1 + 2 * (j - 87))

/-- Assign the weights one and two. -/
@[expose]
def weights (i : ℕ) : Lanes :=
  OddCatalog.small (fun j => ⟨once j ||| twiceSites j, twiceSites j, 0⟩) i

/-- Cross-correlation of the ten sites with the weights. -/
@[expose]
def measure (t : ℕ) : Lanes :=
  total (fun i => times (mark (ten i)) (weights ((i + t) % 29))) 29

/-- Some skew product fails to vanish. -/
@[expose]
def skewed : ℕ :=
  Plane.anyBit (fun i => (diff (measure (i + 1)) (measure (29 - (i + 1)))).nz) 14

theorem admissible : OddCatalog.walk 30 ten (fun _ => 1) 29 10 = DigitCheck.mask 59803 ∧
    Plane.anyBit sizes 5 = DigitCheck.mask 59803 ∧ collisions = 0 ∧
    OddCatalog.walk 29 ten id 29 0 &&& DigitCheck.mask 59803 = DigitCheck.mask 59803 ∧
    Triples.smaller ten = 0 := by decide +kernel

theorem sorted : OddCatalog.gt (fun j => tag j >>> 1) tag 92 = DigitCheck.mask 59802 := by
  decide +kernel

theorem balanced : skewed = 0 := by decide +kernel

end ConductorDescent.Twin
