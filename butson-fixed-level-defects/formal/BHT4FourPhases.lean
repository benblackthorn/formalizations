module

public import BHT4ComplexRelations
public import BHT4CubicUnit
public import Mathlib.Analysis.Complex.Circle

public section

/- Powers below are signed powers of the two labelled
   tenth-power triples. No density theorem is imported by assertion. -/
namespace BHP3CRT.Cubic.Quintic.Phases

open BHP3CRT.Rotations

/-- Two circle coordinates for a triple with product one. -/
abbrev Plane := Circle × Circle
/-- Four-torus parametrizing the two product-one triples. -/
abbrev Four := Plane × Plane

/-- Complete two unit phases to a triple whose product is one. -/
@[expose] noncomputable def fill (p : Plane) : Label → ℂ
  | .o => p.1
  | .a => p.2
  | .b => ↑((p.1*p.2)⁻¹ : Circle)

/-- Circle character of the four-torus with the specified integer frequencies. -/
@[expose] noncomputable def character (p : Four) (a b c d : ℤ) : Circle :=
  (p.1.1^a * p.1.2^b) * (p.2.1^c * p.2.2^d)

/-- A character taking a root-of-unity value at the point must have zero frequency. -/
@[expose] def PowerFree (p : Four) : Prop :=
  ∀ (a b c d : ℤ) (n : ℕ), 0 < n → character p a b c d ^ n = 1 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem free_of_law (p : Four) (law : RelationLaw (fill p.1) (fill p.2)) :
    PowerFree p := by
  intro a b c d n hn h
  have e : (mono (fill p.1) a b 0 * mono (fill p.2) c d 0)^n = 1 := by
    simpa only [mono, fill, character, Circle.coe_pow, Circle.coe_zpow, Circle.coe_mul,
      Circle.coe_one, zpow_zero, mul_one] using congrArg (fun u : Circle => (u : ℂ)) h
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := (law a b 0 c d 0).mp ⟨n,hn,e⟩
  exact ⟨ha.trans hb,hb,hc.trans hd,hd⟩

end BHP3CRT.Cubic.Quintic.Phases
