module

public import Cyc22FixtureNine
public import Cyc22FixtureFirst

public section

/- Only closed residue-ring equalities are decided; the prime
instance is a visible caller for the field-level interfaces. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.First

/-- Eight row-combination coefficients for each evaluation point modulo 90971. -/
def coefficients (k : D) : Fin 8 → ZMod 90971 :=
  match k.val with
  | 0 => vec8 68993 44211 75042 65593 5708 25378 53582 25378
  | 1 => vec8 53064 28204 60140 59885 44211 31086 56209 31086
  | 2 => vec8 81268 78696 57059 78441 25123 12530 18238 12530
  | 3 => vec8 22233 25123 59035 15674 28204 75297 63022 75297
  | 4 => vec8 47356 5708 21637 53318 78696 37653 81864 37653
  | 5 => vec8 47356 5708 21637 53318 78696 37653 81864 37653
  | 6 => vec8 22233 25123 59035 15674 28204 75297 63022 75297
  | 7 => vec8 81268 78696 57059 78441 25123 12530 18238 12530
  | 8 => vec8 53064 28204 60140 59885 44211 31086 56209 31086
  | _ => vec8 68993 44211 75042 65593 5708 25378 53582 25378

/-- Entry test for recovering the omitted row at index four modulo 90971. -/
abbrev check (k : D) (j : Fin 9) : Prop :=
  (∑ i, coefficients k i * sample A (x k) (ρ i) j) = sample A (x k) 4 j

private theorem omitted0 : ∀ j : Fin 9, check 0 j :=
  cover9 (fun j => check 0 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted1 : ∀ j : Fin 9, check 1 j :=
  cover9 (fun j => check 1 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted2 : ∀ j : Fin 9, check 2 j :=
  cover9 (fun j => check 2 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted3 : ∀ j : Fin 9, check 3 j :=
  cover9 (fun j => check 3 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted4 : ∀ j : Fin 9, check 4 j :=
  cover9 (fun j => check 4 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted5 : ∀ j : Fin 9, check 5 j :=
  cover9 (fun j => check 5 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted6 : ∀ j : Fin 9, check 6 j :=
  cover9 (fun j => check 6 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted7 : ∀ j : Fin 9, check 7 j :=
  cover9 (fun j => check 7 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted8 : ∀ j : Fin 9, check 8 j :=
  cover9 (fun j => check 8 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted9 : ∀ j : Fin 9, check 9 j :=
  cover9 (fun j => check 9 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem omitted : ∀ i : Fin 10, ∀ j : Fin 9, check i j :=
  cover10 (fun i => ∀ j : Fin 9, check i j)
    omitted0 omitted1 omitted2 omitted3 omitted4 omitted5 omitted6 omitted7 omitted8 omitted9

theorem upper (k : D) : Upper 8 (sample A (x k)) :=
  extend_row _ (coefficients k) (omitted k)

private def inverseRows (i : Fin 8) : Fin 8 → ZMod 90971 :=
  match i.val with
  | 0 => vec8 59164 48802 64557 43286 51971 81334 11737 3034
  | 1 => vec8 8487 82484 13017 11012 3684 87287 79959 77954
  | 2 => vec8 21533 76110 41140 76245 65336 80450 79042 14999
  | 3 => vec8 32445 60533 63467 50475 53321 59840 89475 45299
  | 4 => vec8 48802 39783 63830 22905 7509 27504 18326 44254
  | 5 => vec8 90157 83055 67574 69743 76924 54462 56866 47045
  | 6 => vec8 47460 18124 20029 79042 32958 78025 65169 23077
  | _ => vec8 55837 45964 30270 11176 72181 76924 54281 17251

/-- Proposed left inverse of the reference pivot modulo 90971. -/
def W : Matrix (Fin 8) (Fin 8) (ZMod 90971) := Matrix.of inverseRows

/-- Eight-by-eight pivot at the first point modulo 90971. -/
def pivot : Matrix (Fin 8) (Fin 8) (ZMod 90971) :=
  (sample A (x 0)).submatrix ρ κ

private theorem inverse_cells0 : ∀ j : Fin 8,
  (W * pivot) 0 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 0 j :=
  cover8 (fun j => (W * pivot) 0 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 0 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells1 : ∀ j : Fin 8,
  (W * pivot) 1 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 1 j :=
  cover8 (fun j => (W * pivot) 1 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 1 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells2 : ∀ j : Fin 8,
  (W * pivot) 2 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 2 j :=
  cover8 (fun j => (W * pivot) 2 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 2 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells3 : ∀ j : Fin 8,
  (W * pivot) 3 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 3 j :=
  cover8 (fun j => (W * pivot) 3 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 3 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells4 : ∀ j : Fin 8,
  (W * pivot) 4 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 4 j :=
  cover8 (fun j => (W * pivot) 4 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 4 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells5 : ∀ j : Fin 8,
  (W * pivot) 5 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 5 j :=
  cover8 (fun j => (W * pivot) 5 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 5 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells6 : ∀ j : Fin 8,
  (W * pivot) 6 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 6 j :=
  cover8 (fun j => (W * pivot) 6 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 6 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem inverse_cells7 : ∀ j : Fin 8,
  (W * pivot) 7 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 7 j :=
  cover8 (fun j => (W * pivot) 7 j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) 7 j)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem inverse_cells : ∀ i : Fin 8,
  ∀ j : Fin 8, (W * pivot) i j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) i j :=
  cover8 (fun i => ∀ j : Fin 8, (W * pivot) i j = (1 : Matrix (Fin 8) (Fin 8) (ZMod 90971)) i j)
    inverse_cells0 inverse_cells1 inverse_cells2 inverse_cells3 inverse_cells4
    inverse_cells5 inverse_cells6 inverse_cells7

theorem live :
    Live ((sample A (x 0)).submatrix ρ κ) := by
  refine ⟨W, ?_⟩
  intro i j
  unfold productCell
  exact decide_eq_true (inverse_cells i j)

end Cyc22.Eleven.Fixture.First
end
