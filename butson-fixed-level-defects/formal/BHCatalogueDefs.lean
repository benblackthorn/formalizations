module

public import BHP8ArrayGeometry

public section

namespace BHCatalogue

/-- Row and column positions in the catalogue. -/
abbrev I := Fin 8

/-- A row-major exponent table at level eight. -/
abbrev Board := I → I → ZMod 8

/-- One coordinate per interior entry after dephasing. -/
abbrev J := Fin 49

/-- On the real side, take twice each Cartesian component in the basis
one and the square root of two. On the rational side separate the four
coefficients of the primitive eighth root in the cyclotomic basis. -/
@[expose] def coeff (real : Bool) (t : Fin 4) (z : ZMod 8) : ℤ × ℤ :=
  if real then
    if t.val < 2 then
      let v := (z.val + 8 - 2 * t.val) % 8
      (if v = 0 then 2 else if v = 4 then -2 else 0,
        if v = 1 ∨ v = 7 then 1 else if v = 3 ∨ v = 5 then -1 else 0)
    else (0,0)
  else (if z.val = t.val then 1 else if z.val = t.val + 4 then -1 else 0,0)

variable {K : Type} [Field K]

/-- A single component of a pair of row equations. -/
@[expose] def row (real : Bool) (h : K) (e : Board) (i k : I) (t : Fin 4)
    (X : Matrix I I K) : K :=
  ∑ j, let c := coeff real t (e i j - e k j)
       ((c.1 : K) + h * (c.2 : K)) * (X i j - X k j)

/-- Dephased system of split row equations. -/
@[expose] def system (real : Bool) (h : K) (e : Board) : Set (Matrix I I K) :=
  {X | (∀ i, X i 0 = 0) ∧ (∀ j, X 0 j = 0) ∧
    ∀ i k, i < k → ∀ t, row real h e i k t X = 0}

/-- A basis of the dephased ambient space whose first d vectors solve the split
equations. Every basis vector is read by a coordinate or equation with nonzero
diagonal coefficient, and the last vectors are all read by equations. -/
@[expose] def Pivot (real : Bool) (h : K) (e : Board) (d : ℕ)
    (B : J → Matrix I I K) : Prop :=
  d ≤ 49 ∧
  (∀ v, (∀ i, B v i 0 = 0) ∧ ∀ j, B v 0 j = 0) ∧
  (∀ v, v.val < d → ∀ i k, i < k → ∀ t, row real h e i k t (B v) = 0) ∧
  ∀ u : J, ∃ s : K, s ≠ 0 ∧
    if u.val < d then
      ∃ i j, ∀ v, B v i j = if u = v then s else 0
    else
      ∃ i k, i < k ∧ ∃ t, ∀ v, row real h e i k t (B v) = if u = v then s else 0

end BHCatalogue
