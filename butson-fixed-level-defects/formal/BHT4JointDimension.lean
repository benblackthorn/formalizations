module

public import BHT4ExtraPlane

public section

/- The same eigenframe supplies the cyclic isomorphism and the two
   off-diagonal witnesses. Only the matrix-axes dimensions are asserted. -/
namespace BHT4Block.Physical

open BHT4Block.Velocity
open BHP3Rect (literal)
open BHP3Rect.Integral (powers)

theorem cyclic_in_joint (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    germs (cyclic (gen ζ hζ 1)) ≤ germs (G ζ hζ) := by
  have sub : cyclic (gen ζ hζ 1) ≤ G ζ hζ := by
    unfold cyclic G
    apply Subgroup.topologicalClosure_mono
    apply Subgroup.closure_mono
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1,rfl⟩
  intro X hx
  obtain ⟨x,b,m,d⟩ := mem_germs.mp hx
  refine mem_germs.mpr ⟨x,b,m.mono ?_,d⟩
  rintro t ⟨y,hy,e⟩
  exact ⟨y,sub hy,e⟩

theorem same_frame (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) (D : Frame (gen ζ hζ 1)) :
    Module.finrank ℝ (germs (C ζ hζ)) = 4 ∧ 6 ≤ Module.finrank ℝ (germs (G ζ hζ)) := by
  let A := literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1
  let B := literal (powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 2
  obtain ⟨u,ends⟩ := arc_onto D.p
  let X := slice D.E D.L (frequency u)
  let Y := B * X * B⁻¹
  have sub := cyclic_in_joint ζ hζ
  have x : X ∈ germs (cyclic (gen ζ hζ 1)) := D.tangent_in u
  have b : B ∈ carrier (G ζ hζ) := second_G ζ hζ
  have y : Y ∈ germs (G ζ hζ) := by
    have inv : B⁻¹ = B.conjTranspose := Matrix.inv_eq_right_inv (unitary_eq b)
    change B * X * B⁻¹ ∈ germs (G ζ hζ)
    rw [inv]
    exact adjoint_action b (sub x)
  have last : slice D.E D.L (fun j => Complex.exp (frequency u j)) = A^10 := by
    have e := phase_arc u 1
    rw [ends] at e
    simp only [Complex.ofReal_one,one_mul] at e
    rw [← e]
    have tie := D.tie
    rw [view_gen_one] at tie
    exact tie
  have bad : X*Y - Y*X ≠ 0 := by
    apply bracket_nonzero D.front D.back (second_unit ζ hζ) (frequency u)
    change slice D.E D.L (fun j => Complex.exp (frequency u j)) *
        (B * slice D.E D.L (fun j => Complex.exp (frequency u j)) * B⁻¹) ≠
      (B * slice D.E D.L (fun j => Complex.exp (frequency u j)) * B⁻¹) *
        slice D.E D.L (fun j => Complex.exp (frequency u j))
    rw [last]
    exact noncommutation_at_root ζ hζ
  exact ⟨D.cyclic_finrank, D.plus_two sub x y bad⟩

theorem physical_dimensions (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    Module.finrank ℝ (axes (C ζ hζ)) = 4 ∧ 6 ≤ Module.finrank ℝ (axes (G ζ hζ)) := by
  obtain ⟨D⟩ := frame_exists ζ hζ
  rw [(physical_axes ζ hζ).2,(physical_axes ζ hζ).1]
  exact same_frame ζ hζ D

end BHT4Block.Physical
