module

public import RFLocalRows
public import Mathlib.Algebra.Algebra.Hom

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (f : A →ₐ[ℂ] S)

theorem map_turn (x : ι → A) (L : Module.Dual ℂ E) :
    f (turn P b x L) = turn P b (f ∘ x) L := by
  simp only [turn, map_sum, map_smul, Function.comp_apply]

theorem map_ray (x : ι → A) (i : I) :
    f (ray P b x i) = ray P b (f ∘ x) i := by
  rw [ray, ray, map_add, AlgHom.commutes, map_turn]

theorem map_pole (s : A) (x : ι → A) (i : I) :
    f (pole P b s x i) = pole P b (f s) (f ∘ x) i := by
  by_cases hi : i ∈ D.R
  · rw [pole, pole, ite_eq_left hi, ite_eq_left hi, map_add, map_one, map_turn]
  · rw [pole, pole, ite_eq_right hi, ite_eq_right hi, map_add, map_mul, AlgHom.commutes, map_ray]

theorem map_normal (w : I → ℂ) (x : ι → A) (d : I → A) :
    f (normalRow P b w x d) = normalRow P b w (f ∘ x) (f ∘ d) := by
  simp only [normalRow, map_sum, map_smul, map_mul, map_ray, Function.comp_apply]

theorem map_radial (w : I → ℂ) (s : A) (x : ι → A) (d : I → A) :
    f (radialRow P b w s x d) = radialRow P b w (f s) (f ∘ x) (f ∘ d) := by
  rw [radialRow, radialRow, map_add, map_mul, AlgHom.commutes, map_normal]

omit [Fintype ι] in
theorem map_angle (w : I → ℂ) (s : A) (d : I → A) (k : ι) :
    f (angleRow P b w s d k) = angleRow P b w (f s) (f ∘ d) k := by
  simp only [angleRow, map_add, map_mul, map_sum, map_smul, Function.comp_apply]

theorem map_rows (w : I → ℂ) (z : Index I ι → A) (j : Index I ι) :
    f (rows P b w z j) = rows P b w (f ∘ z) j := by
  rcases j with (tag | (k | i))
  · cases tag
    · exact map_radial P b f w (radial z) (coords z) (invs z)
    · change f (normalRow P b D.w (coords z) (invs z) * guardInv z - 1) = _
      simp only [map_sub, map_mul, map_one, map_normal]; rfl
  · exact map_angle P b f w (radial z) (invs z) k
  · change f (pole P b (radial z) (coords z) i * invs z i - 1) = _
    simp only [map_sub, map_mul, map_one, map_pole]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
