module

public import BHCatalogueDefs

public section

namespace BHCatalogue

/-- Signed 17-bit entries are stored consecutively. -/
@[expose] def part (x : ℕ) : ℤ :=
  if x % 131072 < 65536 then (x % 131072 : ℕ) else ((x % 131072 : ℕ) : ℤ) - 131072

/-- Leave seven extra bits per coordinate before simultaneous row operations. -/
@[expose] def pack : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, x => part x + 16777216 * pack n (x / 131072)

/-- Range used by the first n packed coordinates. -/
@[expose] def modulus (n : ℕ) : ℤ := 16777216 ^ n

/-- Packed coordinates in the bases 1 and √2. -/
abbrev Code := ℤ × ℤ

/-- Data for the simultaneous changes of basis. -/
abbrev Blocks := I → I → ℕ × ℕ

/-- A row of the basis, encoded across all 49 columns at once. -/
@[expose] def read (b : Blocks) (i j : I) : Code :=
  (pack 49 (b i j).1, pack 49 (b i j).2)

/-- Multiplication by the two small coefficients of a split row equation. -/
@[expose] def term (real : Bool) (c X : Code) : Code :=
  (c.1 * X.1 + (if real then 2 else 0) * c.2 * X.2, c.1 * X.2 + c.2 * X.1)

/-- Packed result of one test row. -/
@[expose] def testRow (real : Bool) (e : Board) (b : Blocks) (i k : I) (t : Fin 4) :
    Code :=
  ∑ j, term real (coeff real t (e i j - e k j)) (read b i j - read b k j)

/-- A reading coordinate, with an integral normalizing factor. -/
abbrev Ticket := I × I × Fin 4 × ℕ

/-- Check the dephasing, all free directions and a nonzero diagonal in the
coordinates or row equations selected by the certificate. -/
@[expose] def Good (real : Bool) (e : Board) (d : ℕ) (b : Blocks)
    (p : J → Ticket) : Prop :=
  d ≤ 49 ∧
  (∀ i, b i 0 = (0,0) ∧ b 0 i = (0,0)) ∧
  (∀ i k, i < k → ∀ t,
    let c := testRow real e b i k t
    c.1 % modulus d = 0 ∧ c.2 % modulus d = 0) ∧
  ∀ u : J, let q := p u
    let s := q.2.2.2
    let target : Code := (s * modulus u.val,0)
    0 < s ∧ s ≤ 65536 ∧
      if u.val < d then read b q.1 q.2.1 = target
      else q.1 < q.2.1 ∧ testRow real e b q.1 q.2.1 q.2.2.1 = target

instance decideGood (real : Bool) (e : Board) (d : ℕ) (b : Blocks) (p : J → Ticket) :
    Decidable (Good real e d b p) := by
  unfold Good
  infer_instance

end BHCatalogue
