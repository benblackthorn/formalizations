module

public import Cyc22EraseSegrePatchUnit
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

/- Parameter polynomials are scalars; taking a power of s does not
   increase the number of ordered product entries in the filtration. -/
/-- Complex polynomial ring in the spreading parameter. -/
abbrev Param := Polynomial ℂ
variable {R : Type} [CommRing R] [Algebra ℂ R]
/-- Polynomial evaluation homomorphism at the parameter value. -/
abbrev ev (s : R) : Param →ₐ[ℂ] R := Polynomial.aeval s
/-- One minus the parameter indeterminate times the supplied polynomial. -/
@[expose] def factor (P : Param) : Param := 1 - Polynomial.X * P

theorem factor_eval (s : R) (P : Param) : ev s (factor P) = 1 - s * ev s P := by
  rw [factor,map_sub,map_one,map_mul,show ev s Polynomial.X = s from Polynomial.aeval_X s]

theorem factor_zero (P : Param) : ev (0 : ℂ) (factor P) = 1 := by
  rw [factor_eval,zero_mul,sub_zero]

/-- Span of a finite family under addition and scaling by parameter polynomials. -/
inductive SpanP (s : R) (K : Finset R) : R → Prop where
  | basic {x : R} : x ∈ K → SpanP s K x
  | zero : SpanP s K 0
  | add {x y : R} : SpanP s K x → SpanP s K y → SpanP s K (x+y)
  | scale (P : Param) {x : R} : SpanP s K x → SpanP s K (ev s P*x)

variable {s x z : R} {K : Finset R}

theorem SpanP.free (hx : SpanP s K x) : SpanP s K (s*x) := by
  have h := SpanP.scale Polynomial.X hx
  rwa [show ev s Polynomial.X = s from Polynomial.aeval_X s] at h

theorem empty_span (hx : SpanP s ∅ x) : x = 0 := by
  induction hx with
  | basic h => simp at h
  | zero => rfl
  | add _ _ ha hb => rw [ha,hb,zero_add]
  | scale _ _ ih => rw [ih,mul_zero]

theorem enlarge (z : R) (hx : SpanP s K x) : SpanP s (insert z K) x := by
  induction hx with
  | basic h => exact .basic (Finset.mem_insert.mpr (.inr h))
  | zero => exact .zero
  | add _ _ ha hb => exact .add ha hb
  | scale P _ ih => exact .scale P ih

theorem split_out (hx : SpanP s (insert z K) x) :
    ∃ (P : Param) (w : R), SpanP s K w ∧ x = w + ev s P*z := by
  induction hx with
  | @basic x h =>
    rcases Finset.mem_insert.mp h with rfl | k
    · exact ⟨1,0,.zero,by rw [map_one,one_mul,zero_add]⟩
    · exact ⟨0,x,.basic k,by rw [map_zero,zero_mul,add_zero]⟩
  | zero => exact ⟨0,0,.zero,by rw [map_zero,zero_mul,add_zero]⟩
  | add _ _ ha hb =>
    obtain ⟨P,c,hc,e⟩ := ha
    obtain ⟨Q,d,hd,f⟩ := hb
    exact ⟨P+Q,c+d,hc.add hd,by rw [e,f,map_add]; ring⟩
  | scale P _ ih =>
    obtain ⟨Q,c,hc,e⟩ := ih
    exact ⟨P*Q,ev s P*c,.scale P hc,by rw [e,map_mul,mul_add,mul_assoc]⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
