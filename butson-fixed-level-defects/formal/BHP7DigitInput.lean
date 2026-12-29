module

public import BHP7QuadraticStatement

public import BHP7Corners
public import BHC5FourierLetter

import BHC5LiteralClock

public section

/-! One 6×6 residue array fixes both Gram tests and all 36×36 corners.
No table, root convention or frame is supplied by this adapter. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.EightGap.Spin.Digits

export BHP7Quadratic (Table)

/-- Order-six seed obtained by applying the chosen root to an exponent table. -/
@[expose] def input (A : Table) (z : ℂ) : Seed := Matrix.of fun i j => tone z (A i j)

/-- Alternating rectangle sum in the exponent ring modulo eight. -/
@[expose] def digit (A : Table) (p q : Cell) : ZMod 8 :=
  A p.1 q.2 + (-A q.1 q.2) + A q.1 p.2 + (-A p.1 p.2)

variable {z : ℂ}

/-- Realize rectangle products by the least nonnegative representatives of their exponents. -/
@[expose] def labels (hz : IsPrimitiveRoot z 8) (A : Table) : Labels (input A z) z where
  code p q := (digit A p q).val
  exact_code p q := by
    change tone z (digit A p q) =
      tone z (A p.1 q.2) * conj (tone z (A q.1 q.2)) *
        tone z (A q.1 p.2) * conj (tone z (A p.1 p.2))
    simp only [digit, tone_add hz, Partial.tone_neg hz]

/-- Each distinct row pair has zero inner product modulo the eighth cyclotomic polynomial. -/
@[expose] def Vanish (A : Table) : Prop :=
  ∀ i k : Fin 6, i ≠ k → ∀ n : Fin (Nat.totient 8),
    (∑ j : Fin 6, (Cyclo.piece 8 (A i j + (-A k j)).val).coeff n.val) = 0

theorem gram_iff (hz : IsPrimitiveRoot z 8) (A : Table) :
    Physical.Gram (fun i j => tone z (A i j)) ↔ Vanish A := by
  have off (i k : Fin 6) :
      (∑ j : Fin 6, tone z (A i j) * conj (tone z (A k j))) = 0 ↔
      ∀ n : Fin (Nat.totient 8),
        (∑ j : Fin 6, (Cyclo.piece 8 (A i j + (-A k j)).val).coeff n.val) = 0 := by
    simp only [Partial.tone_neg hz, ← tone_add hz]
    have h := Cyclo.rational_slots hz (fun j => (A i j + (-A k j)).val) (fun _ => 1)
    simp only [map_one, mul_one] at h
    exact h
  constructor
  · intro h i k ne
    exact (off i k).mp ((h i k).trans (ite_eq_right ne))
  intro h i k
  by_cases eq : i = k
  · subst k
    simp only [Partial.tone_neg hz, ← tone_add hz, add_neg_cancel]
    simp [tone]
  rw [ite_eq_right eq]
  exact (off i k).mpr (h i k eq)

theorem core (hz : IsPrimitiveRoot z 8) (A : Table)
    (hr : Vanish A) (hc : Vanish (fun i j => A j i))
    (p q : Cell) (hu : Nat.Coprime (digit A p q).val 8) :
    Core (input A z) := by
  refine ⟨?_, (gram_iff hz A).mpr hr, (gram_iff hz (fun i j => A j i)).mpr hc, ?_⟩
  · intro i j
    change (z ^ (A i j).val) ^ 8 = 1
    rw [← pow_mul, Nat.mul_comm _ 8, pow_mul, hz.pow_eq_one, one_pow]
  refine ⟨z ^ (digit A p q).val, hz.pow_of_coprime _ hu, q.1, p.1, p.2, q.2, ?_⟩
  change tone z (A p.1 q.2) * tone z (A q.1 p.2) =
    tone z (digit A p q) * (tone z (A p.1 p.2) * tone z (A q.1 q.2))
  simp only [← tone_add hz]
  apply congrArg (tone z)
  unfold digit
  ring

end Butson.EightGap.Spin.Digits
end
