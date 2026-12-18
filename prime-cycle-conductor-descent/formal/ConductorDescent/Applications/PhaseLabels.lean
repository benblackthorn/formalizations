module

public import ConductorDescent.Statements.Cycles

/-!
# Fifth-power labels

The labels of a row are the fifth powers in its completion.
They include one and the fifth power of every physical entry.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Fintype G]

/-- The fifth powers of the letters of a completed row. -/
@[expose]
noncomputable def labels (W : G → ℂ) : Finset ℂ :=
  Finset.univ.image fun x => completedRow W x ^ 5

/-- The correction always contributes the label one. -/
theorem one_label (W : G → ℂ) : 1 ∈ labels W :=
  Finset.mem_image.mpr ⟨none, Finset.mem_univ _, one_pow _⟩

/-- The fifth power of each physical entry is a label. -/
theorem label_mem (W : G → ℂ) (x : G) : W x ^ 5 ∈ labels W :=
  Finset.mem_image.mpr ⟨some x, Finset.mem_univ _, rfl⟩

end ConductorDescent
