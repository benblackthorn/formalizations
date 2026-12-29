module

public import Cyclic22TaggedShoreExchange
public import Mathlib.Data.Finset.Image

public section

/-! Finset-selected relations for literal C22 shore tags, by extension by zero and restriction.
No reflection, rank or matroid. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore

/-- Labels belonging to the selected time and frequency subset at length 22. -/
abbrev SelectedTag22 (s : Finset FourierTag22) := {i : FourierTag22 // i ∈ s}

/-- The image keeps the physical label; it only swaps its tag. -/
@[expose] def swapSelected22 (s : Finset FourierTag22) : Finset FourierTag22 :=
  s.map tagSwap22.toEmbedding

theorem mem_swapSelected22 (s : Finset FourierTag22) (i : FourierTag22) :
    i ∈ swapSelected22 s ↔ tagSwap22.symm i ∈ s :=
  Finset.mem_map_equiv (f := tagSwap22)

/-- Extend coefficients on selected labels by zero. -/
@[expose] noncomputable def zeroExtend22 (s : Finset FourierTag22)
    (c : SelectedTag22 s → ℂ) (i : FourierTag22) : ℂ :=
  if hi : i ∈ s then c ⟨i, hi⟩ else 0

end Legendre.Kary.Signed.Cyclic22Shore
