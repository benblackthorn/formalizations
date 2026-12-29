module

public import BHP7RowCheck
public import BHP7SixReadout

public section

/-! Original pivot, free, and residual rows on the one ordered Six table.
The prefixes are obligations, not results of a checker run. -/
noncomputable section
namespace Butson.EightGap.Spin.Digits.Six.SingleRows

variable {r d : ℕ}

/-- Eighth-root dot product for an entry of the selected pivot product. -/
@[expose] def pivotL (b : Bool) (e : (Fin r ⊕ Fin d) ≃ Cell) (ρ : Fin r → Cell)
    (N : Matrix (Fin r) (Fin r) Octic) (i j : Fin r) : Octic :=
  Octic.dot (fun k => N i k) (fun k => Octic.entry table b (ρ k) (Scaled.piv e j))

/-- Diagonal comparison value for the pivot product with scale `m`. -/
@[expose] def pivotR (m : ℤ) (i j : Fin r) : Octic :=
  if i = j then Octic.integer m else Octic.integer 0

/-- Product of the inverse numerator with one selected free column. -/
@[expose] def middleL (b : Bool) (e : (Fin r ⊕ Fin d) ≃ Cell) (ρ : Fin r → Cell)
    (N : Matrix (Fin r) (Fin r) Octic) (i : Fin r) (j : Fin d) : Octic :=
  Octic.dot (fun k => N i k) (fun k => Octic.entry table b (ρ k) (Scaled.free e j))

/-- Scaled free-column entry in an arbitrary single-system row. -/
@[expose] def schurL (b : Bool) (e : (Fin r ⊕ Fin d) ≃ Cell) (m : ℤ)
    (x : Cell) (j : Fin d) : Octic :=
  Octic.mul (Octic.integer m) (Octic.entry table b x (Scaled.free e j))

/-- Eighth-root reconstruction of a scaled entry using all pivot columns. -/
@[expose] def schurR (b : Bool) (e : (Fin r ⊕ Fin d) ≃ Cell)
    (T : Matrix (Fin r) (Fin d) Octic) (x : Cell) (j : Fin d) : Octic :=
  Octic.dot (fun i => Octic.entry table b x (Scaled.piv e i)) (fun i => T i j)

/-- Complete row comparisons imply the three identities of the single-system certificate. -/
def fromRows (b : Bool) (m : ℤ) (e : (Fin r ⊕ Fin d) ≃ Cell) (ρ : Fin r → Cell)
    (N : Matrix (Fin r) (Fin r) Octic) (T : Matrix (Fin r) (Fin d) Octic)
    (hp : ∀ i, RowCheck.Prefix (pivotL b e ρ N) (pivotR (r := r) m) i r)
    (hm : ∀ i, RowCheck.Prefix (middleL b e ρ N) (fun i j => T i j) i d)
    (hs : ∀ x, RowCheck.Prefix (schurL b e m) (schurR b e T) x d) :
    SingleTicket b r d m where
  e := e
  ρ := ρ
  N := N
  T := T
  pivot := RowCheck.rows (pivotL b e ρ N) (pivotR (r := r) m) hp
  middle := RowCheck.rows (middleL b e ρ N) (fun i j => T i j) hm
  schur := RowCheck.rows (schurL b e m) (schurR b e T) hs

end Butson.EightGap.Spin.Digits.Six.SingleRows
end
