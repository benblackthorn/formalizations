module

public import ConductorDescent.SmallNorm.TernaryExterior
public import ConductorDescent.SmallNorm.TernaryOrbit
public import ConductorDescent.SmallNorm.TernaryRoleGate
public import ConductorDescent.SmallNorm.TernaryOrbitGate
public import ConductorDescent.SmallNorm.TernaryCatalogue

/-!
# Testing exterior profiles on the remaining readings

The low three bits record which comparison to use. The fourth bit
chooses the lag origin for a forced comparison. The free readings
must check every possible origin of their partner. If the two
profiles agree at such an origin, the resulting key cannot carry
the two different required bits.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

/-- The three low bits choose which comparison applies to the profile. -/
@[expose]
def role (v : ℕ) := roleGate.read 4 v % 8

/-- The fourth bit marks a lag origin for an anchored comparison. -/
@[expose]
def originBit (v : ℕ) : Bool := 8 ≤ roleGate.read 4 v

/-- Role required of a complementary reading, with six marking an impossible partner. -/
@[expose]
def partner (r : ℕ) := if r = 2 then 6 else if r = 3 then 4 else if r = 4 then 3 else r

/-- Check every permitted matching at one lag origin against the exterior profile bit. -/
@[expose]
def Item.matches (x : Item) (s : Fin 10) (forced : Bool) :=
  let v := spin x.pulse s
  let u := if forced then v else ceiling - v
  (routes (classes x.n) forced).all fun l =>
    let y := spin (x.exterior l) s
    let z := if forced then y else ceiling - y
    orbitGate.read 1 (u * modulus + orbit z) == forced.toNat

/-- Ratio of class zero to class one. -/
@[expose]
def Item.anchored (x : Item) : Prop :=
  sparse x.n ∧ 1 < classes x.n ∧ ∃ s, originBit (spin x.pulse s) = true ∧
    x.matches s true = true

/-- Arbitrary partial matching, in every required alignment. -/
@[expose]
def Item.free (x : Item) : Prop :=
  sparse x.n ∧ ∀ s, originBit (ceiling - spin x.pulse s) = true → x.matches s false = true

/-- Conditions on the template and its exterior comparisons for the assigned role. -/
@[expose]
def Item.fits (x : Item) (r : ℕ) : Prop :=
  (r = 0 ∧ x.n = 0) ∨ (r = 1 ∧ dense x.n) ∨ r = 2 ∨
    (r = 3 ∧ x.anchored) ∨ (r = 4 ∧ x.free) ∨ (r = 5 ∧ x.anchored ∧ x.free)

/-- Check the assigned role and the partner role at every rotation of the complement. -/
@[expose]
def Item.passes (x : Item) : Prop :=
  x.fits (role x.pulse) ∧
  ∀ s, role (ceiling - spin x.pulse s) = partner (role x.pulse)

instance anchoredDec (x : Item) : Decidable x.anchored := by
  unfold Item.anchored
  infer_instance

instance freeDec (x : Item) : Decidable x.free := by
  unfold Item.free
  infer_instance

instance fitsDec (x : Item) (r : ℕ) : Decidable (x.fits r) := by
  unfold Item.fits
  infer_instance

instance passesDec (x : Item) : Decidable x.passes := by
  unfold Item.passes
  infer_instance

/-- Check the role conditions on a run of consecutive catalogue indices. -/
@[expose]
def block (a n : ℕ) := (List.range n).all (fun i => decide (catalogue (a + i)).passes)

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
