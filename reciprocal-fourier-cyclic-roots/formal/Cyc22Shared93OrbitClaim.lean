module

public import Cyc22Shared93Claim
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

open scoped BigOperators

namespace Cyc22.Shared93.Orbit

/-- Finite subset of sites used as one shore of an orbit cell. -/
abbrev Shore := Finset Site
/-- Ordered pair of shores in the shared orbit. -/
abbrev Cell := Shore × Shore
/-- Nonzero residue keys available as slopes. -/
abbrev NZ := {x : Key // x ≠ 0}
/-- Affine translation key and nonzero residue slope. -/
abbrev Code := Key × NZ

/-- Odd lift of the nonzero affine slope. -/
@[expose] def slope (g : Code) := label true g.2.val
/-- Affine map of sites with the chosen translation parity. -/
@[expose] def lift (b : Bool) (g : Code) (i : Site) := slope g * i + label b g.1
/-- Image of a shore under the lifted affine map. -/
@[expose]
def act (b : Bool) (g : Code) (s : Shore) : Shore := s.image (lift b g)

/-- Fourier block on a pair of orbit shores. -/
@[expose]
noncomputable def block (q : ℂ) (s t : Shore) : Matrix ↥s ↥t ℂ :=
  Matrix.of fun i j => entry q i.val j.val

/-- Deficit from the smaller side length with the sign of the total size. -/
@[expose] noncomputable def signed (q : ℂ) (p : Cell) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card) *
    (((min p.1.card p.2.card : ℕ) : ℤ) - ((block q p.1 p.2).rank : ℤ))

theorem signed_eq (q : ℂ) (p : Cell) :
    signed q p = (-1 : ℤ) ^ (p.1.card + p.2.card) *
      (((min p.1.card p.2.card : ℕ) : ℤ) - ((block q p.1 p.2).rank : ℤ)) := rfl

end Cyc22.Shared93.Orbit
