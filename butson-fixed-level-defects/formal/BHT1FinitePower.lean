module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

public section

/- The exponent is the size of the determinant image. No enumeration
   of the ambient group or a chosen generator presentation. -/
namespace Butson.TensorScale

variable {G : Type*} [Group G]

theorem scalar_power (m : G →* ℂ) (finite : (Set.range m).Finite) :
    ∃ q : ℕ, 0 < q ∧ ∀ g, (m g)^q = 1 := by
  classical
  let S := Set.range m
  let : Fintype S := finite.fintype
  let move (g : G) (x : S) : S := ⟨m g * x.val,by
    obtain ⟨a,ha⟩ := x.property
    exact ⟨g*a,by rw [map_mul,ha]⟩⟩
  have back (g : G) (x : S) : move g⁻¹ (move g x) = x := by
    apply Subtype.ext
    change m g⁻¹ * (m g * x.val) = x.val
    rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have nz : (∏ x : S, x.val) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    obtain ⟨a,ha⟩ := x.property
    rw [← ha]
    intro h
    have eq : m a * m a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    rw [h,zero_mul] at eq
    exact zero_ne_one eq
  refine ⟨Fintype.card S,Fintype.card_pos_iff.mpr ⟨⟨m 1,1,rfl⟩⟩,?_⟩
  intro g
  let e : S ≃ S := {
    toFun := move g
    invFun := move g⁻¹
    left_inv := back g
    right_inv := fun x => by simpa only [inv_inv] using back g⁻¹ x }
  have perm : (∏ x : S, m g * x.val) = ∏ x : S, x.val :=
    Fintype.prod_equiv e (fun x => m g * x.val) (fun x => x.val) (fun _ => rfl)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at perm
  exact mul_right_cancel₀ nz (perm.trans (one_mul _).symm)

theorem det_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : G →* Matrix ι ι ℂ) (finite : (Set.range fun g => (A g).det).Finite) :
    ∃ q : ℕ, 0 < q ∧ ∀ g, (A g).det^q = 1 := by
  let m : G →* ℂ := {
    toFun := fun g => (A g).det
    map_one' := by rw [map_one,Matrix.det_one]
    map_mul' := fun x y => by rw [map_mul,Matrix.det_mul] }
  exact scalar_power m finite

end Butson.TensorScale
