module

public import BHT11SwapGraph
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/-! Exact complex dimension from a two-sided component certificate.
No Fintype on State and no count of edges is needed. -/
noncomputable section
namespace Butson.ShiftChart.Swap.Graph

/-- Complex functions constant along every edge allowed by the selected twists. -/
@[expose] def values (U : F → Prop) : Submodule ℂ (State → ℂ) where
  carrier := {f | ∀ {u : F}, U u → ∀ s i t j : F,
    f (left u s i t j) = f (right u s i t j)}
  zero_mem' := by intro u hu s i t j; rfl
  add_mem' := by
    intro f g hf hg u hu s i t j
    exact congrArg₂ (· + ·) (hf hu s i t j) (hg hu s i t j)
  smul_mem' := by
    intro c f hf u hu s i t j
    exact congrArg (fun z : ℂ => c • z) (hf hu s i t j)

variable {U : F → Prop} {L : Type}

/-- Identify a function constant on components with its values on representatives. -/
def readLabels (C : Certificate U L) : values U ≃ₗ[ℂ] (L → ℂ) where
  toFun f l := f.val (C.rep l)
  invFun a := ⟨fun x => a (C.label x), by
    intro u hu s i t j
    exact congrArg a (C.stable hu s i t j)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact (edge_iff C f.val).mp f.property (C.rep (C.label x)) x (C.onto (C.label x))
  right_inv a := by
    funext l
    exact congrArg a (C.onto l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem components_dim [Fintype L] (C : Certificate U L) :
    Module.finrank ℂ (values U) = Fintype.card L := by
  rw [(readLabels C).finrank_eq, Module.finrank_pi]

end Butson.ShiftChart.Swap.Graph
end
