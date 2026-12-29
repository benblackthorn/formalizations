module

public import RFT41OrdinarySmaller
public import Mathlib.Order.Filter.AtTopBot.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive Filter
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

/-- Refinements of each simplex eventually lie in the range of the cover comparison. -/
abbrev EventuallyCovered (r : ℕ → Raising.{u}) : Prop :=
  ∀ (n : ℕ) (x : simplexQ.{u} n ⟶ TopCat.of (s ∪ t : Set A)), ∀ᶠ k in atTop,
    act x n (refineOp (r k) (simplexQ n) n (basic n)) ∈ smallRange s t n

theorem all_eventual (r : ℕ → Raising.{u}) (h : EventuallyCovered s t r)
    (n : ℕ) (v : (chains (s ∪ t)).X n) :
    ∀ᶠ k in atTop, refineOp (r k) (TopCat.of (s ∪ t : Set A)) n v ∈ smallRange s t n := by
  let W := TopCat.of (s ∪ t : Set A)
  let N := smallRange s t n
  let P : Submodule ℚ (cq W n) :=
    { carrier := {z | ∀ᶠ k in atTop, refineOp (r k) W n z ∈ N}
      zero_mem' := Eventually.of_forall fun k => by rw [map_zero]; exact N.zero_mem
      add_mem' := fun ha hb => Filter.Eventually.mono (Filter.Eventually.and ha hb) fun k hk => by
        rw [map_add]; exact N.add_mem hk.1 hk.2
      smul_mem' := fun a _ ha => Filter.Eventually.mono ha fun k hk => by
        rw [map_smul]; exact N.smul_mem a hk }
  refine all_atoms (X := W) (n := n) P ?_ v
  intro x
  change ∀ᶠ k in atTop, refineOp (r k) W n (atom n x) ∈ N
  exact (h n x).mono fun k hk => by rw [refine_atom]; exact hk

theorem quasi_of_eventual (r : ℕ → Raising.{u}) (h : EventuallyCovered s t r) :
    _root_.QuasiIso (comparison s t) := by
  apply comparison_quasi s t
  apply small_fill s t
  intro n x
  obtain ⟨k, hk⟩ := (all_eventual s t r h n x).exists
  exact ⟨r k, hk⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
