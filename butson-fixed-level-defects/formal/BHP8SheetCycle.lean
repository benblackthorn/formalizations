module

public import BHP8SheetProjection
public import BHP8AxisReceive

public section

/- Three intermediate sheets for the cyclic component. No receipt
   normalizes a matrix product nested inside another product. -/
namespace Butson.EightMoment.Exact
open Butson.EightMoment.Rotation (Mat U V three)

/-- Exact four-step orbit of the complement and traces of the three intermediate matrices. -/
structure CheckedCycle (M T₁ T₂ T₃ : Sheet) : Prop where
  /-- The untwisted operator starts the complementary orbit at its first power. -/
  forward : EqualRows (product (letter 1) M) T₁
  /-- Acting on the first power gives the second. -/
  second : EqualRows (product (letter 1) T₁) T₂
  /-- Acting on the second power gives the third. -/
  third : EqualRows (product (letter 1) T₂) T₃
  /-- A fourth application recovers the complementary projection. -/
  back : EqualRows (product (letter 1) T₃) M
  /-- The exponent-three twist acts on the complement by the third untwisted power. -/
  reverse : EqualRows (product (letter three) M) T₃
  /-- Trace of the first complementary power is ten. -/
  tr1 : TraceAt T₁ 10
  /-- Trace of the second complementary power is ten. -/
  tr2 : TraceAt T₂ 10
  /-- Trace of the third complementary power is ten. -/
  tr3 : TraceAt T₃ 10

/-- Complex matrix identities for the finite cyclic part of the seed action. -/
structure CycleReadout (M : Mat Cell) : Prop where
  /-- The two generators act inversely on the complement. -/
  uv : U*V*M = M
  /-- The fourth untwisted power fixes every vector of the complement. -/
  fourth : U^4*M = M
  /-- The trace after one untwisted step is ten. -/
  tr1 : (U*M).trace = 10
  /-- The trace after two untwisted steps is ten. -/
  tr2 : (U^2*M).trace = 10
  /-- The trace after three untwisted steps is ten. -/
  tr3 : (U^3*M).trace = 10

theorem cycle_of_rows {M T₁ T₂ T₃ : Sheet} (d : CheckedCycle M T₁ T₂ T₃) :
    CycleReadout (unpack (root 8) M) := by
  have forward (A D : Sheet) (h : EqualRows (product (letter 1) A) D) :
      U * unpack (root 8) A = unpack (root 8) D := by
    simpa only [unpack_letter,U] using read_multiply fourth (letter 1) A D h
  have e₁ := forward M T₁ d.forward
  have e₂ : U^2 * unpack (root 8) M = unpack (root 8) T₂ := by
    rw [pow_two,mul_assoc,e₁,forward T₁ T₂ d.second]
  have e₃ : U^3 * unpack (root 8) M = unpack (root 8) T₃ := by
    rw [show U^3 = U * U^2 from pow_succ' U 2,mul_assoc,e₂,forward T₂ T₃ d.third]
  have eV : V * unpack (root 8) M = unpack (root 8) T₃ := by
    simpa only [unpack_letter,V] using read_multiply fourth (letter three) M T₃ d.reverse
  have last := forward T₃ M d.back
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,eV,last]
  · rw [show U^4 = U * U^3 from pow_succ' U 3,mul_assoc,e₃,last]
  · rw [e₁,unpack_trace (root 8) T₁ 10 d.tr1]; norm_num
  · rw [e₂,unpack_trace (root 8) T₂ 10 d.tr2]; norm_num
  · rw [e₃,unpack_trace (root 8) T₃ 10 d.tr3]; norm_num

end Butson.EightMoment.Exact
