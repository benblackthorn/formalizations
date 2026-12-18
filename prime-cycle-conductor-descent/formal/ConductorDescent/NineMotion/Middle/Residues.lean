module

public import ConductorDescent.NineMotion.Middle.Third

/-!
# Two short square tables

The least significant bit includes zero. For exclusion
we only need that each square occurs in the table.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Pairs

/-- Bit table for the squares modulo 59, including zero. -/
@[expose] def table59 : ℕ := 156326468341437115
/-- Bit table for the squares modulo 233, including zero. -/
@[expose] def table233 : ℕ :=
  11407298157331152343070632129032946256988158338589093115578919345316759

private theorem squares59 : ∀ r : ZMod 59, table59.testBit (r^2).val = true := by
  decide +kernel

private theorem squares233 : ∀ r : ZMod 233, table233.testBit (r^2).val = true := by
  decide +kernel

/-- The two arguments entering each character sum. -/
@[expose] def positive (p w c k : ℕ) := probe p w (k+1) (field p c)
/-- Evaluate the profile at the inverse of the character indexed by k + 1. -/
@[expose] def negative (p w c k : ℕ) := probe p w (28-k) (field p c)

/-- Agreement of the mask sizes and both sets of square tests. -/
structure Pass (u c : ℕ) : Prop where
  size : c >>> 174 = sizeOfMask u
  first : ∀ k < 14, table59.testBit (necessary (at59 u k : ZMod 59)
    (positive 59 3 c k) (negative 59 3 c k)).val = true
  second : ∀ k < 14, table233.testBit (necessary (at233 u k : ZMod 233)
    (positive 233 2 c k) (negative 233 2 c k)).val = true

variable {u k : ℕ} {U V : Mask}

private theorem check {p w x : ℕ} (hp : 15 ≤ p) (hw : (w : ZMod p)^29 = 1)
    (h : allowed U.card V.card) (hk : k < 14)
    (hx : (x : ZMod p) = value w (lag k) (alone U)) :
    ∃ r : ZMod p, necessary x (positive p w (Rows.code U V) k)
      (negative p w (Rows.code U V) k) = r^2 := by
  have hn : (↑(28-k : ℕ) : Site) = -lag k := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [lag,← Nat.cast_add,show 28-k+(k+1)=29 by omega]
    decide
  rw [positive,negative,hx,value_score hp h,value_score hp h,hn]
  exact square hw (lag k) U V

theorem Represents.pass (hr : Represents u U) (h : allowed U.card V.card) :
    Pass u (Rows.code U V) := by
  refine ⟨(read_size h).trans hr.card.symm,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy⟩ := check (w := 3) (p := 59) (by decide) (by decide) h hi (hr.first i hi)
    rw [hy,squares59]
  intro i hi
  obtain ⟨y,hy⟩ := check (w := 2) (p := 233) (by decide) (by decide) h hi (hr.second i hi)
  rw [hy,squares233]

end ConductorDescent.NineMotion.Middle.Square
