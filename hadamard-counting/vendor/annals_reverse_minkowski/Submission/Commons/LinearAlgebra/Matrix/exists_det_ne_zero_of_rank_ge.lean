/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-! # Selecting independent vectors from a finite family -/

@[expose] public section

set_option linter.style.haveILetI false

namespace Commons.LinearAlgebra.Matrix

/-- If the subspace spanned by the family `v : ι → V` has dimension at least `k`,
then some `k` of the vectors are linearly independent (picked via an embedding of `Fin k`). -/
lemma exists_linearIndependent_comp_fin {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] (v : ι → V) {k : ℕ}
    (h : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin k ↪ ι, LinearIndependent K (v ∘ e) := by
  classical
  obtain ⟨κ, a, hainj, hspan, hli⟩ := exists_linearIndependent' K v
  letI : Finite κ := Finite.of_injective a hainj
  letI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = Module.finrank K (Submodule.span K (Set.range (v ∘ a))) := by
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli)
  have hcard : Fintype.card κ = Module.finrank K (Submodule.span K (Set.range v)) := by
    rw [hspan] at hc
    exact hc
  have hkle : k ≤ Fintype.card κ := hcard ▸ h
  let eκ : Fin k → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE hkle
  have hκinj : Function.Injective eκ := by
    dsimp [eκ]
    exact (Equiv.injective (Fintype.equivFin κ).symm).comp (Fin.castLE_injective hkle)
  refine ⟨⟨a ∘ eκ, hainj.comp hκinj⟩, ?_⟩
  simpa [Function.comp_assoc] using hli.comp eκ hκinj


end Commons.LinearAlgebra.Matrix
