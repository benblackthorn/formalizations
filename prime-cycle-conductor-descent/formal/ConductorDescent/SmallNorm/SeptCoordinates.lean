module

public import ConductorDescent.SmallNorm.FibrePatterns

/-!
# Changes of coordinates at order ten

A generator of the subgroup of order five may be replaced by
any other generator. In dihedral time the distinguished
involution may also be replaced by any reflection. For the
symbol names we can change the representative of a free coset
and permute cosets with identical inventories.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

/-- Four choices of the generator and, in dihedral time, five
choices of the reflection. -/
@[expose]
def timeIndex (d : Bool) (g i : ℕ) : ℕ :=
  ((g % 4 + 1) * i + (if d then g / 4 else 0) * (i / 5)) % 5 + 5 * (i / 5)

/-- Number of changes of time coordinates. -/
@[expose]
def actions (d : Bool) : ℕ := if d then 20 else 4

/-- The field of each class gives the image of its first symbol.
The other two symbols follow in cyclic order. -/
@[expose]
def rename (f x : ℕ) : ℕ :=
  let h := Time.digit f (x / 3)
  3 * (h / 3) + (h + x) % 3

/-- Lexicographically earlier after changing the time and symbol coordinates. -/
@[expose]
def earlier (d : Bool) (w g f : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    let i := 9 - n
    let a := rename f (Time.digit w (timeIndex d g i))
    let b := Time.digit w i
    a < b || (a == b && earlier d w g f n)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
