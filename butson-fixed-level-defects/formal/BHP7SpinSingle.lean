module

public import BHP7SignRows
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import BHP7Attach

public section

/-! Use the literal embedded cyclotomic field, not an abstract
isomorphic field with an unspecified primitive-root choice. -/

noncomputable section
open Butson.SheetMeasure
namespace Butson.EightGap.Spin

/-- Subfield of the complex numbers generated over the rationals by `z`. -/
abbrev Exact (z : ℂ) := ↥(IntermediateField.adjoin ℚ ({z} : Set ℂ))

/-- The chosen complex generator regarded as an element of its generated field. -/
def atom (z : ℂ) : Exact z :=
  ⟨z, IntermediateField.subset_adjoin ℚ ({z} : Set ℂ) (show z ∈ ({z} : Set ℂ) by simp)⟩

/-- Inclusion of the generated field into the complex numbers. -/
@[expose] def incl (z : ℂ) : Exact z →+* ℂ :=
  (IntermediateField.adjoin ℚ ({z} : Set ℂ)).val.toRingHom

theorem base (z : ℂ) : incl z (atom z) = z := by rfl

variable {H : Seed} {z : ℂ}

/-- Signed equation matrix over the generated field using the exact rectangle exponents. -/
@[expose] def ordinary (e : Labels H z) (b : Bool) : Matrix Cell Cell (Exact z) :=
  Matrix.of fun p q => atom z ^ e.code p q * weight (Exact z) b p q

theorem ordinary_link (s : Core H) (e : Labels H z) (b : Bool) (x : Cell → ℂ) :
    x ∈ mode (single H) (sign ℂ b) ↔
      ((ordinary e b).map (incl z)).mulVec x = 0 := by
  have reduce : x ∈ mode (single H) (sign ℂ b) ↔
      (rectangle H).mulVec x = sign ℂ b • x :=
    ⟨fun h => h (), fun h _ => h⟩
  rw [reduce, sign_rows s.balanced, funext_iff]
  refine forall_congr' (fun p => ?_)
  change _ ↔ (∑ q, incl z (atom z ^ e.code p q * weight (Exact z) b p q) * x q) = 0
  simp only [map_mul, map_pow, base, cast_weight, e.exact_code, mul_assoc]

end Butson.EightGap.Spin
end
