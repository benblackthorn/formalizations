module

public import ConductorDescent.Applications.SparseSums
public import ConductorDescent.Applications.SparseCombination

/-!
# Reading a combination at the two sign words

For each row extend its signs through the fixed sites. The
affine coordinate is always one. The resulting scalar product
contains two lag sums and the constant coefficient.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

open Triples
open Progression (Coeffs)
open Unequal (Test action)

/-- The two time blocks followed by the affine term. -/
@[expose]
def joined (f g : ℕ → Lanes) (z : Lanes) (i : ℕ) : Lanes :=
  if i < 29 then f i else if i < 58 then g (i - 29) else z

/-- The two completed sign words and the affine coordinate. -/
@[expose]
def values (A X Z : Part) (u v : Coeffs) (j : ℕ) : ZMod 5 :=
  if j < 29 then extend A X u j else if j < 58 then extend Z A v (j - 29 : ℕ) else 1

variable {q p n : ℕ} {A X Z : ℕ → ℕ} {u v : Coeffs}

theorem signs (h : Test (read A p) (read X p) (read Z p) u v n) (j : ℕ) :
    values (read A p) (read X p) (read Z p) u v j = 1 ∨
      values (read A p) (read X p) (read Z p) u v j = -1 := by
  rw [values]
  split
  · exact sign h.first _
  split
  · exact sign (by rw [Finset.union_comm]; exact h.second) _
  exact .inl rfl

theorem blocks_score (hp : p < q) (h : Test (read A p) (read X p) (read Z p) u v n)
    (L : ℕ → Lanes) (z : Lanes) :
    scalar p 59 (joined (combine q A X L 28) (combine q Z A L 29) z)
      (values (read A p) (read X p) (read Z p) u v) =
      ((∑ t ∈ Finset.range 28, (L t).atBit p *
        action (read A p) (read X p) u (t + 1 : ℕ)) + (L 28).atBit p * (-1) +
      ((∑ t ∈ Finset.range 28, (L t).atBit p *
        action (read Z p) (read A p) v (t + 1 : ℕ)) + (L 29).atBit p * 1)) + z.atBit p := by
  have hz : Twin.Signs (read Z p ∪ read A p)ᶜ v := by rw [Finset.union_comm]; exact h.second
  rw [scalar, Finset.sum_range_succ, show joined (combine q A X L 28)
    (combine q Z A L 29) z 58 = z from rfl]
  have ht : values (read A p) (read X p) (read Z p) u v 58 = 1 := by simp [values]
  rw [ht, mul_one, show (58 : ℕ) = 29 + 29 by decide, Finset.sum_range_add,
    ← h.law.left, ← h.law.right, ← contribution hp h.first, ← contribution hp hz]
  refine congrArg (· + z.atBit p) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    simp only [joined, values, ite_eq_left hh]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  simp only [joined, values, ite_eq_right (show ¬29 + i < 29 by omega),
    ite_eq_left (show 29 + i < 58 by omega),
    Nat.add_sub_cancel_left]

end ConductorDescent.SparseRows
