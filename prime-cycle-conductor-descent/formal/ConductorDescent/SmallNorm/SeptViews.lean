module

public import ConductorDescent.SmallNorm.SeptCoordinates
public import ConductorDescent.SmallNorm.SeptDeltas

/-!
# The same contrast in both time coordinates

The two rows may use different sets of coordinates. Test the
generator with least pair of residues, comparing each pair with
its complement. For the dihedral group choose the reflection in
the same way. Test every tie. Complementary contrasts then have
a common choice of time coordinates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Read both nine-bit fields belonging to the same lag. -/
@[expose]
def duo (v i : ℕ) : ℕ :=
  dsimp% only [NatOps.mul, NatOps.shr, NatOps.band]
    (v >>> (9 * i)) &&& (511 + (511 <<< 81))

/-- Read the fields of a lag after changing time coordinates. -/
@[expose]
def look (d : Bool) (g v i : ℕ) :=
  dsimp% only [NatOps.add, NatOps.sub]
    duo v (timeIndex d g (i + 1) - 1)

/-- Reorder the nine lags. -/
@[expose]
def view (d : Bool) (g v : ℕ) : ℕ :=
  dsimp% only [NatOps.add, NatOps.shl]
    let a := look d g v
    a 0 + (a 1 <<< 9) + (a 2 <<< 18) + (a 3 <<< 27) + (a 4 <<< 36) +
      (a 5 <<< 45) + (a 6 <<< 54) + (a 7 <<< 63) + (a 8 <<< 72)

/-- The same score on a pair and on its complement. -/
@[expose]
def score (v i : ℕ) : ℕ := NatOps.smaller (duo v i) (4 + (4 <<< 81) - duo v i)

/-- Score of a least rotation. -/
@[expose]
def rotationScore (v : ℕ) : ℕ :=
  NatOps.smaller (NatOps.smaller (score v 0) (score v 1)) (NatOps.smaller (score v 2) (score v 3))

/-- Score of a least reflection. -/
@[expose]
def reflectionScore (v : ℕ) : ℕ :=
  NatOps.smaller (NatOps.smaller (score v 4) (score v 5))
    (NatOps.smaller (score v 6) (NatOps.smaller (score v 7) (score v 8)))

/-- Choose a least rotation first. For each tie in dihedral time,
check every least reflection as well. The action index is `i + 4*j`. -/
@[expose]
def panels (d : Bool) (v : ℕ) (test : ℕ → Bool) : Bool :=
  allBefore (fun i => score v i != rotationScore v ||
    (if d then allBefore (fun j =>
      score v (4 + j) != reflectionScore v || test (i + 4 * j)) 5
    else test i)) 4

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
