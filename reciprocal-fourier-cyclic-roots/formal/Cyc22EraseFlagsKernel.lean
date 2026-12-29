module

public import Cyc22LiveKernel
public import Cyc22EraseSupportTest

public section

/- One fixed ambient vector space for all row and column moves.
   The kernel dimension is proved for the original subFourier q A V. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Linear functional reading a single time coordinate. -/
@[expose] def readTime (i : G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear functional reading a single forward Fourier coordinate. -/
@[expose] def readWave (q : ℂ) (i : G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun z := fwd q z i
  map_add' u v := by simp only [fwd,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t v := by
    change fwd q (t • v) i = t * fwd q v i
    rw [fwd,fwd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm (phase q i j) t (v j)

/-- Subspace of vectors supported on the columns and vanishing in the selected Fourier rows. -/
@[expose] def K (q : ℂ) (A V : Finset G) : Submodule ℂ (G → ℂ) where
  carrier := {z | (∀ i, i ∉ V → z i = 0) ∧ (∀ j ∈ A, fwd q z j = 0)}
  zero_mem' := by
    refine ⟨fun i _ => rfl,fun j _ => ?_⟩
    exact map_zero (readWave q j)
  add_mem' := by
    intro z z' hz hz'
    constructor
    · intro i hi
      change z i + z' i = 0
      rw [hz.1 i hi,hz'.1 i hi,add_zero]
    · intro j hj
      change readWave q j (z+z') = 0
      rw [map_add]
      exact (show fwd q z j + fwd q z' j = 0 by rw [hz.2 j hj,hz'.2 j hj,add_zero])
  smul_mem' := by
    intro t z hz
    constructor
    · intro i hi
      change t * z i = 0
      rw [hz.1 i hi,mul_zero]
    · intro j hj
      change readWave q j (t • z) = 0
      rw [map_smul]
      exact (show t * fwd q z j = 0 by rw [hz.2 j hj,mul_zero])

open Cyc22.LengthInterface.Boundary renaming Null → small

/-- Signal extended by zero from the selected columns. -/
@[expose] def fill := @Cyc22.LengthInterface.Boundary.pad

theorem inside (V : Finset G) (a : ↥V → ℂ) :
    (fun i : ↥V => fill V a i.val) = a := by
  funext i
  simp only [fill,Boundary.pad,dite_eq_left i.property]

theorem back (a : ↥(small q A V)) : fill V a.val ∈ K q A V := by
  have off (i : G) (hi : i ∉ V) : fill V a.val i = 0 := by rw [fill,Boundary.pad,dite_eq_right hi]
  refine ⟨off,?_⟩
  intro j hj
  have eqn := block_read q A V _ off ⟨j,hj⟩
  have van : (subFourier q A V).mulVec a.val = 0 := a.property
  rw [inside,van] at eqn
  exact eqn.symm

theorem restricts (z : ↥(K q A V)) :
    (fun i : ↥V => z.val i.val) ∈ small q A V := by
  change (subFourier q A V).mulVec (fun i : ↥V => z.val i.val) = 0
  funext j
  rw [block_read q A V z.val z.property.1 j]
  exact z.property.2 j.val j.property

/-- Linear equivalence given by restricting a supported signal to the selected columns. -/
@[expose] def clip (q : ℂ) (A V : Finset G) : K q A V ≃ₗ[ℂ] small q A V where
  toFun z := ⟨_,restricts z⟩
  invFun a := ⟨_,back a⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    change fill V (fun j : ↥V => z.val j.val) i = z.val i
    by_cases hi : i ∈ V
    · rw [fill,Boundary.pad,dite_eq_left hi]
    · rw [fill,Boundary.pad,dite_eq_right hi,z.property.1 i hi]
  right_inv a := Subtype.ext (inside V a.val)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Complex dimension of the supported Fourier kernel. -/
abbrev dim (q : ℂ) (A V : Finset G) := Module.finrank ℂ (K q A V)

theorem read_rank (q : ℂ) (A V : Finset G) :
    (subFourier q A V).rank + dim q A V = V.card := by
  have eqn := (subFourier q A V).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at eqn
  change (subFourier q A V).rank + Module.finrank ℂ (small q A V) =
      Module.finrank ℂ (↥V → ℂ) at eqn
  rw [← (clip q A V).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at eqn
  exact eqn

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
