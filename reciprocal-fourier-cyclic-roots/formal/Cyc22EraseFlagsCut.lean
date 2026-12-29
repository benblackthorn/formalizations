module

public import Cyc22EraseFlagsKernel

public section

/- Adjoining one scalar row or deleting one free coordinate is an
   actual one-dimensional kernel cut if the witness is nonzero there. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

variable {M N : Submodule ℂ (G → ℂ)} {f : (G → ℂ) →ₗ[ℂ] ℂ}

/-- Restriction of a linear functional to a subspace. -/
@[expose] def slice (M : Submodule ℂ (G → ℂ)) (f : (G → ℂ) →ₗ[ℂ] ℂ) :=
  f.comp M.subtype

/-- Linear equivalence from a cut subspace to the kernel of the restricted functional. -/
@[expose] def cutIso (cut : ∀ z, z ∈ N ↔ z ∈ M ∧ f z = 0) :
    N ≃ₗ[ℂ] LinearMap.ker (slice M f) where
  toFun z := ⟨⟨z.val,((cut z.val).mp z.property).1⟩,((cut z.val).mp z.property).2⟩
  invFun z := ⟨z.val.val,(cut z.val.val).mpr ⟨z.val.property,z.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)

theorem one_drop (cut : ∀ z, z ∈ N ↔ z ∈ M ∧ f z = 0)
    (mem : x ∈ M) (nz : f x ≠ 0) :
    Module.finrank ℂ N + 1 = Module.finrank ℂ M := by
  have top : LinearMap.range (slice M f) = ⊤ := by
    apply le_antisymm le_top
    intro a _
    refine ⟨(a / f x) • (⟨x,mem⟩ : M),?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ a nz
  have dims := (slice M f).finrank_range_add_finrank_ker
  rw [← (cutIso cut).finrank_eq,top] at dims
  have one : Module.finrank ℂ (⊤ : Submodule ℂ ℂ) = 1 := by simp
  rw [one,Nat.add_comm] at dims
  exact dims

theorem insert_row (i : G) (mem : x ∈ K q A V) (nz : fwd q x i ≠ 0) :
    (subFourier q (insert i A) V).rank = (subFourier q A V).rank + 1 := by
  have cut (z : G → ℂ) :
      z ∈ K q (insert i A) V ↔ z ∈ K q A V ∧ readWave q i z = 0 := by
    constructor
    · intro h
      exact ⟨⟨h.1,fun j hj => h.2 j (Finset.mem_insert.mpr (Or.inr hj))⟩,
        h.2 i (Finset.mem_insert_self i A)⟩
    · rintro ⟨h,hi⟩
      refine ⟨h.1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with same | old
      · subst j; exact hi
      · exact h.2 j old
  have smallDim : dim q (insert i A) V + 1 = dim q A V := one_drop cut mem nz
  have rOld := read_rank q A V
  have rNew := read_rank q (insert i A) V
  have z := rNew.trans rOld.symm
  rw [← smallDim,← Nat.add_assoc,Nat.add_right_comm _ _ 1] at z
  exact Nat.add_right_cancel z

theorem erase_column (i : G) (hi : i ∈ V) (mem : x ∈ K q A V) (nz : x i ≠ 0) :
    (subFourier q A (V.erase i)).rank = (subFourier q A V).rank := by
  have cut (z : G → ℂ) :
      z ∈ K q A (V.erase i) ↔ z ∈ K q A V ∧ readTime i z = 0 := by
    constructor
    · intro h
      refine ⟨⟨?_,h.2⟩,h.1 i (fun e => (Finset.mem_erase.mp e).1 rfl)⟩
      intro j hj
      exact h.1 j (fun e => hj (Finset.mem_erase.mp e).2)
    · rintro ⟨h,zero⟩
      refine ⟨?_,h.2⟩
      intro j hj
      by_cases same : j = i
      · subst j; exact zero
      · exact h.1 j (fun e => hj (Finset.mem_erase.mpr ⟨same,e⟩))
  have smallDim : dim q A (V.erase i) + 1 = dim q A V := one_drop cut mem nz
  have rOld := read_rank q A V
  have rNew := read_rank q A (V.erase i)
  have card := Finset.card_erase_add_one hi
  have z : (subFourier q A (V.erase i)).rank + dim q A (V.erase i) + 1 =
      (V.erase i).card + 1 := congrArg (fun n : ℕ => n + 1) rNew
  rw [Nat.add_assoc,smallDim,card] at z
  exact Nat.add_right_cancel (z.trans rOld.symm)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
