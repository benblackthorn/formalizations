module

public import RFT21CapBaseInterface
public import RFT21CapRankInterface
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- Finset labels can repeat vectors. The subset rank is the finrank
   of the span of their image, exactly as in the Face definition. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
open scoped BigOperators Classical
open Module

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
variable (L : ι → V)

omit [DecidableEq ι] in
theorem block_mono {A B : Finset ι} (h : A ⊆ B) : block L A ≤ block L B := by
  unfold block
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,h hi,rfl⟩

omit [AddCommGroup V] [Module ℂ V] in
theorem image_add (e : ι) (A : Finset ι) :
    L '' (↑(insert e A) : Set ι) = insert (L e) (L '' (A : Set ι)) := by
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨i,h,rfl⟩)
  · intro hv
    rcases Set.mem_insert_iff.mp hv with h | ⟨i,hi,rfl⟩
    · exact ⟨e,Finset.mem_insert_self _ _,h.symm⟩
    · exact ⟨i,Finset.mem_insert.mpr (Or.inr hi),rfl⟩

theorem block_same {e : ι} {A : Finset ι} (h : L e ∈ block L A) :
    block L (insert e A) = block L A := by
  unfold block
  rw [image_add]
  exact Submodule.span_insert_eq_span h

omit [DecidableEq ι] in
theorem row_empty : rowRank L ∅ = 0 := by
  rw [rowRank, block, Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]

variable [Module.Finite ℂ V]

theorem row_step (e : ι) (A : Finset ι) : rowRank L (insert e A) ≤ rowRank L A + 1 := by
  unfold rowRank
  by_cases hz : L e = 0
  · have mem : L e ∈ block L A := by rw [hz]; exact (block L A).zero_mem
    rw [block_same L mem]
    exact Nat.le_succ _
  · let U := Submodule.span ℂ ({L e} : Set V)
    have one : finrank ℂ U = 1 := finrank_span_singleton (K := ℂ) hz
    have join : block L (insert e A) = U ⊔ block L A := by
      unfold block
      rw [image_add,Submodule.span_insert]
    have add := Submodule.finrank_sup_add_finrank_inf_eq U (block L A)
    rw [join]
    calc
      _ ≤ finrank ℂ (U ⊔ block L A : Submodule ℂ V) +
          finrank ℂ (U ⊓ block L A : Submodule ℂ V) := Nat.le_add_right _ _
      _ = finrank ℂ U + finrank ℂ (block L A) := add
      _ = finrank ℂ (block L A) + 1 := by rw [one, Nat.add_comm]

theorem row_law : Marginal (rowRank L) where
  mono := fun h => Submodule.finrank_mono (block_mono L h)
  step := row_step L
  closed := by
    intro e A B h he
    have same : block L A = block L (insert e A) :=
      Submodule.eq_of_le_of_finrank_eq (block_mono L (Finset.subset_insert e A)) he.symm
    have mem : L e ∈ block L A := by
      rw [same]
      unfold block
      exact Submodule.subset_span ⟨e,Finset.mem_insert_self _ _,rfl⟩
    unfold rowRank
    exact congrArg (fun U : Submodule ℂ V => finrank ℂ U)
      (block_same L (block_mono L h mem))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
