module

public import BHP6PackedRestriction
import BHP6DitaReal
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public section

namespace BHP6.SignedBase

open Complex Matrix
open scoped ComplexConjugate
open BHP6.Dita (Tangent extract extract_add extract_smul put tangent_put extract_put)

/-- Embed the dephased tangent space into the kernel on the 25 unmarked entries. -/
private noncomputable def intoKernel (u v : ℝ) :
    ↥(Tangent ⟨u,v⟩) →ₗ[ℝ] ↥((physical u v).mulVecLin.ker) where
  toFun Y := ⟨restrict25 Y.val, restrict25_ker u v Y.property⟩
  map_add' Y Z := Subtype.ext (map_add restrict25 Y.val Z.val)
  map_smul' t Y := Subtype.ext (map_smul restrict25 t Y.val)

private theorem intoKernel_injective (u v : ℝ) : Function.Injective (intoKernel u v) := by
  intro Y Z h
  apply Subtype.ext
  exact restrict25_injective (c := ⟨u,v⟩) Y.property Z.property (congrArg Subtype.val h)

/-- Read the four selected coordinates of a tangent vector of the circle family. -/
private noncomputable def coordinates (c : ℂ) : ↥(Tangent c) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun Y := extract Y.val
  map_add' Y Z := extract_add Y.val Z.val
  map_smul' t Y := extract_smul t Y.val

/-- The lower bound on nullity uses only a family of valid velocities
and its left inverse. It does not use uniqueness of reconstruction, the
defect theorem or a determinant computation. -/
theorem defect_sandwich (u v : ℝ) (hc : u*u + v*v = 1) :
    4 ≤ BHP6.Dita.defect ofRealHom ⟨u,v⟩ ∧
    BHP6.Dita.defect ofRealHom ⟨u,v⟩ ≤ Module.finrank ℝ ↥((physical u v).mulVecLin.ker) := by
  let c : ℂ := ⟨u,v⟩
  have unit : c * conj c = 1 := by
    apply Complex.ext
    · simpa [c, Complex.mul_re] using hc
    · simp [c, Complex.mul_im]; ring
  have onto : Function.Surjective (coordinates c) :=
    fun z => ⟨⟨put c z, tangent_put unit z⟩, extract_put c z⟩
  have inj := intoKernel_injective u v
  let : FiniteDimensional ℝ ↥(Tangent c) := FiniteDimensional.of_injective _ inj
  have lo := LinearMap.finrank_le_finrank_of_surjective onto
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at lo
  have read : BHP6.Dita.defect ofRealHom ⟨u,v⟩ = Module.finrank ℝ ↥(Tangent c) := by
    change Module.finrank ℝ ↥(Submodule.span ℝ
      (↑(Tangent c) : Set (Matrix BHP6.Dita.Site BHP6.Dita.Site ℝ))) = _
    rw [Submodule.span_eq]
  rw [read]
  exact ⟨lo, LinearMap.finrank_le_finrank_of_injective inj⟩

end BHP6.SignedBase
