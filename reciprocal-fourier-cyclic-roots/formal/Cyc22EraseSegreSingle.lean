module

public import Cyc22EraseSegreProper

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ}

/-- Grid indexing the products of time and reciprocal coordinates. -/
abbrev Index := G × G

/-- Product of one time coordinate and one reciprocal coordinate on the central chart. -/
@[expose] def Z (q : ℂ) (z : Index) : Critical q central := timeX q z.1 * timeD q z.2

theorem reciprocal (q : ℂ) (z : Index) :
    Z q (z.2,z.1) * Z q z = 1 := by
  calc
    _ = (timeX q z.2 * timeD q z.2) * (timeX q z.1 * timeD q z.1) := by
      change timeX q z.2 * timeD q z.1 * (timeX q z.1 * timeD q z.2) = _
      ring
    _ = _ := by rw [(central_rows q).time,(central_rows q).time,mul_one]

/-- Anchored plane whose reference form selects a single entry. -/
@[expose] def coordinate (z : Index) := anchored (fun y => if y = z then 1 else 0)

theorem pick (q : ℂ) (z : Index) : value (coordinate z) q = Z q z := by
  let E := algebraMap ℂ (Critical q central)
  have term (y : Index) :
      E ((coordinate z).coeff y) * (timeX q y.1 * timeD q y.2) =
        if y = z then Z q y else 0 := by
    change E (if y = z then 1 else 0) * Z q y = _
    by_cases h : y = z <;> simp [h]
  change (∑ y : Index, E ((coordinate z).coeff y) * (timeX q y.1 * timeD q y.2)) =
    Z q z
  simp only [term]; simp

/-- Exact normalized polynomial identity for EVERY ordered time
    product. The input transversality is still on the original roster. -/
theorem slot_equation (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (z : Index) :
    ∃ (E : TimeWords →ₐ[ℂ] Critical q central) (P : TimeWords),
      E P = Z q z ∧ ∀ y : Index, E (MvPolynomial.X y) * Z q z = Z q y := by
  let d := coordinate z
  let v := Z q (z.2,z.1)
  have inv : v * Z q z = 1 := reciprocal q z
  have unit : v * sectionValue d (timeX q) (timeD q) = 1 := by
    change v * value (coordinate z) q = 1
    rw [pick,inv]
  obtain ⟨r,hr,hF,_⟩ := section_map (d := d) (central_rows q) v unit
  obtain ⟨A,hA⟩ := regular_split hq rad k₀ d
  have eqn : v = r A * (v * v) := by
    have h := congrArg r hA
    rwa [map_mul,map_mul,hr] at h
  have solve : r A = Z q z := by
    calc
      _ = r A * ((v * Z q z) * (v * Z q z)) := by rw [inv,mul_one,mul_one]
      _ = (r A * (v * v)) * (Z q z * Z q z) := by ring
      _ = Z q z := by rw [← eqn,← mul_assoc,inv,one_mul]
  obtain ⟨P,hP⟩ := d.generated hq A
  refine ⟨r.comp (segreMap (d.F q)),P,(congrArg r hP).trans solve,?_⟩
  intro y
  change r (segreMap (d.F q) (MvPolynomial.X y)) * Z q z = _
  rw [segreMap,MvPolynomial.aeval_X,hF]
  change v * Z q y * Z q z = _
  calc
    _ = (v * Z q z) * Z q y := by ring
    _ = _ := by rw [inv,one_mul]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
