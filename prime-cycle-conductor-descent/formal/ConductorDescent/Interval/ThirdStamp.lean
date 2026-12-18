module

public import ConductorDescent.Interval.ThirdDecode

/-!
# Matching the two columns at lag one

The six residues and the weighted congruence have to add
to zero in pairs. Packing them into a single natural number
provides a necessary test, without a decoding assumption.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

/-- Negate a residue when comparing the second row. -/
@[expose]
def residue (neg : Bool) (m n : ℕ) : ℕ :=
  if neg then (m - n % m) % m else n % m

/-- The weight modulo forty-nine before reduction. -/
@[expose]
def weight (f : Fin 7 → ℕ) : ℕ :=
  f 1 + 2*f 2 + 3*f 3 + 4*f 4 + 5*f 5 + 6*f 6

/-- Encode all required congruences at one quotient lag. -/
@[expose]
def stamp (neg : Bool) (p : Digits.Triple) (r : Row) : ℕ :=
  let f := digit (product p r)
  let g := fun d => residue neg 7 (f d)
  g 1 + 7*(g 2 + 7*(g 3 + 7*(g 4 + 7*(g 5 + 7*(g 6 + 7*residue neg 49 (weight f))))))

variable {A B : Grid} {D E : Strip} {p : Shape}

private theorem agree (x y : ℕ) (h : (x + y) % 7 = 0) :
    residue false 7 x = residue true 7 y := by
  simp only [residue, Bool.false_eq_true, ite_false, ite_true]
  rw [Nat.add_mod] at h
  omega

private theorem equal (f g : Fin 7 → ℕ)
    (h : (∑ i, (f i + g i) * i.val) ≡ 0 [MOD 49]) :
    residue false 49 (weight f) = residue true 49 (weight g) := by
  have eq : (∑ i, (f i + g i) * i.val) = weight f + weight g := by
    rw [← total_eq]
    change (f 0 + g 0) * 0 + ((f 1 + g 1) * 1 + ((f 2 + g 2) * 2 + ((f 3 + g 3) * 3 +
      ((f 4 + g 4) * 4 + ((f 5 + g 5) * 5 + (f 6 + g 6) * 6))))) = _
    unfold weight
    omega
  rw [eq, Nat.ModEq, Nat.add_mod] at h
  simp only [residue, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem stamp_read (h : Diagram A B D E p) (x : Valid p.1) (y : Valid p.2) :
    stamp false p.1 (read D p.1) = stamp true p.2 (read E p.2) := by
  let u := Multiplicative.ofAdd (1 : Fin 3)
  have l : digit (product p.1 (read D p.1)) = mass D u := product_read h.left x
  have r : digit (product p.2 (read E p.2)) = mass E u := product_read h.right y
  have a (d : Fin 7) (ne : d ≠ 0) := agree _ _ (h.residue u ne)
  simp only [stamp, l, r, a 1 (by decide), a 2 (by decide), a 3 (by decide),
    a 4 (by decide), a 5 (by decide), a 6 (by decide), equal _ _ (h.weighted u)]

end ConductorDescent.Interval.Third
