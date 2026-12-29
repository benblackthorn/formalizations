module

public import BHT4AngularLamps
public import BHT4VelocityPath

public section

/- Recover an explicit display with canonical phase coordinates. Each
   actual column has its own project(addressOf j), including repeats. -/
namespace BHT4Block.Velocity

open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Cubic.Quintic.Phases
open BHP3CRT.Rotations BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed
open BHP3Rect (Site literal)
open BHP3Rect.Integral (powers)

/-- Diagonal phase at a spectral position after the tenth-power identification. -/
@[expose] noncomputable def phase (x : Four) (j : Pack) : ℂ :=
  (pick (project (addressOf j))).val x

/-- Imaginary infinitesimal phase at a spectral position for the chosen angular speeds. -/
@[expose] noncomputable def frequency (u : Angles) (j : Pack) : ℂ :=
  (speed u (project (addressOf j)) : ℂ) * Complex.I

theorem phase_arc (u : Angles) (t : ℝ) :
    phase (arc u t) = fun j => Complex.exp ((t : ℂ) * frequency u j) := by
  funext j
  unfold phase frequency
  rw [pick_arc, Circle.coe_exp, Complex.ofReal_mul, mul_assoc]

private theorem complete (x : Label → ℂ) (h : ∀ i, ‖x i‖ = 1)
    (prod : x .o * x .a * x .b = 1) : ∃ q : Plane, fill q = x := by
  let a : Circle := ⟨x .o, mem_sphere_zero_iff_norm.mpr (h .o)⟩
  let b : Circle := ⟨x .a, mem_sphere_zero_iff_norm.mpr (h .a)⟩
  refine ⟨(a,b),?_⟩
  funext i
  cases i
  · rfl
  · rfl
  · change (↑((a*b)⁻¹ : Circle) : ℂ) = x .b
    rw [Circle.coe_inv, Circle.coe_mul]
    change (x .o * x .a)⁻¹ = x .b
    have nz : x .o * x .a ≠ 0 := by
      intro z
      rw [z,zero_mul] at prod
      exact zero_ne_one prod
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz,prod]

theorem literal_chart (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ (p : Four) (E : Matrix Site Pack ℂ) (L : Matrix Pack Site ℂ),
      PowerFree p ∧ E*L = 1 ∧ L*E = 1 ∧
      slice E L (phase p) = (literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1)^10 := by
  obtain ⟨R,S,T,U,law,law10,eq⟩ := complex_relations ζ hζ
  have first : ten R .o * ten R .a * ten R .b = 1 := by
    simpa only [mono, zpow_zero, zpow_one, mul_one, one_mul] using
      (eq 1 1 1 0 0 0).mpr ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  have second : ten S .o * ten S .a * ten S .b = 1 := by
    simpa only [mono, zpow_zero, zpow_one, mul_one, one_mul] using
      (eq 0 0 0 1 1 1).mpr ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  have ru (i : Label) : ‖ten R i‖ = 1 := by
    rw [ten, Complex.norm_pow, triple_unit hζ T, one_pow]
  have su (i : Label) : ‖ten S i‖ = 1 := by
    rw [ten, Complex.norm_pow, triple_unit (hζ.pow_of_coprime 2 (by decide)) U, one_pow]
  obtain ⟨x,hx⟩ := complete (ten R) ru first
  obtain ⟨y,hy⟩ := complete (ten S) su second
  let p : Four := (x,y)
  have slots : phase p = fun j : Pack => lamp R S (project (addressOf j)) :=
    funext fun j => pick_at (p := p) hx hy (project (addressOf j))
  obtain ⟨E,L,front,back,tie⟩ := actual_ten hζ T U law
  refine ⟨p,E,L,free_of_law p ?_,front,back,?_⟩
  · change RelationLaw (fill x) (fill y)
    rw [hx,hy]
    exact law10
  · rw [slice, slots, ← tie, Matrix.mul_assoc, front, Matrix.mul_one]

end BHT4Block.Velocity
