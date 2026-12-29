module

public import Cyc22DigitsLabelCentralFlatKernel
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

variable {q : C22ProjectiveRoot} {U V X Y : Shore} {v w : Word}

/-- Extend a nonzero vector of the actual transposed kernel by
zero, without changing the Fourier root or either ordered mask. -/
theorem word_of_loss (hp : 0 < loss q (sites (U,V))) : ∃ w, WordOn q U V w := by
  rw [loss_kernel] at hp
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (lineKernel q U V) by omega)
  let w : Word := fun i => if hi : i ∈ U then x.val ⟨i,hi⟩ else 0
  have hw : restrictWord U w = x.val := by
    funext i
    exact dite_eq_left i.property
  have hs (i : Fin 22) (hi : w i ≠ 0) : i ∈ U := by
    by_contra hn
    exact hi (dite_eq_right hn)
  refine ⟨w,?_,hs,?_⟩
  · intro h
    apply hx
    apply Subtype.ext
    rw [← hw,h]; rfl
  · intro j hj
    have he := restrict_transform (q := q) hs (V := V) ⟨j,hj⟩
    rw [hw,LinearMap.mem_ker.mp x.property] at he
    exact he

theorem WordOn.mono (h : WordOn q X Y w) (hb : Below (X,Y) (U,V)) :
    WordOn q U V w :=
  ⟨h.active,fun i hi => hb.1 (h.row i hi),fun j hj => h.column j (hb.2 hj)⟩

theorem WordOn.multiple (hv : WordOn q U V v) (hw : WordOn q U V w)
    (he : loss q (sites (U,V)) = 1) : ∃ c : ℂ, ∀ i, w i = c * v i := by
  let x : lineKernel q U V := ⟨_,hv.kernel⟩
  let y : lineKernel q U V := ⟨_,hw.kernel⟩
  have hx : x ≠ 0 := fun h => hv.restrict_ne (congrArg Subtype.val h)
  rw [loss_kernel] at he
  have hd : Module.finrank ℂ (lineKernel q U V) = 1 := by omega
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hd hx y
  refine ⟨c,fun i => ?_⟩
  by_cases hi : i ∈ U
  · exact (congrFun (congrArg Subtype.val hc) ⟨i,hi⟩).symm
  · have h₁ : w i = 0 := not_ne_iff.mp fun hn => hi (hw.row i hn)
    have h₂ : v i = 0 := not_ne_iff.mp fun hn => hi (hv.row i hn)
    rw [h₁,h₂,mul_zero]

theorem WordOn.tight (hv : WordOn q X Y v) (hw : WordOn q U V w)
    (he : loss q (sites (U,V)) = 1) (hb : Below (X,Y) (U,V)) :
    WordOn q X Y w := by
  obtain ⟨c,h⟩ := (hv.mono hb).multiple hw he
  refine ⟨hw.active,?_,?_⟩
  · intro i hi
    exact hv.row i fun hn => hi (by rw [h,hn,mul_zero])
  · intro j hj
    have hm : c22ActualPositiveTransform q w j = c * c22ActualPositiveTransform q v j := by
      unfold c22ActualPositiveTransform
      simp only [h,mul_assoc,Finset.mul_sum]
    rw [hm,hv.column j hj,mul_zero]

theorem word_core (hw : WordOn q U V w) (he : loss q (sites (U,V)) = 1)
    {B : Masks} (hc : sites B = core q (sites (U,V))) :
    WordOn q B.1 B.2 w := by
  have h : 0 < loss q (sites B) := by rw [hc,core_one he]; decide
  obtain ⟨v,hv⟩ := word_of_loss (U := B.1) (V := B.2) h
  have hB : Below B (U,V) := sites_subset.mp (by rw [hc]; exact core_subset q _)
  exact hv.tight hw he hB

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
