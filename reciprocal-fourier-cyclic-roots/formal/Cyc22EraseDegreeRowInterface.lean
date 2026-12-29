module

public import Cyc22FixtureSeparation
public import Cyc22EraseDegreePriceInterface
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

/- Project the span of actual selected forms onto pulse coordinates
   outside A. Precisely the rows B of the original F[B,Aᶜ] survive. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant.Marks
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped BigOperators Classical

variable (q : ℂ) (J : Finset Mark)

/-- Subset of the twenty-two time or frequency positions. -/
abbrev Mask := Cyc22.Eleven.Fixture.Transport.Cover.Shore
/-- Time positions selected by a set of marks. -/
@[expose] def times (J : Finset Mark) : Mask := Finset.univ.filter fun i => Sum.inl i ∈ J
/-- Frequency positions selected by a set of marks. -/
@[expose] def tones (J : Finset Mark) : Mask := Finset.univ.filter fun j => Sum.inr j ∈ J

theorem time_mem (J : Finset Mark) (i : G) : i ∈ times J ↔ Sum.inl i ∈ J := by
  simp [times]

theorem tone_mem (J : Finset Mark) (j : G) : j ∈ tones J ↔ Sum.inr j ∈ J := by
  simp [tones]

/-- Linear map evaluating functionals on the selected unit pulses. -/
@[expose] def pick (T : Mask) : Cap.Test G →ₗ[ℂ] (↥T → ℂ) where
  toFun f i := f (Cap.pulse G i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection of the selected span onto the complementary time coordinates. -/
@[expose] def project : Cap.block (L q) J →ₗ[ℂ] (↥((times J)ᶜ) → ℂ) :=
  (pick ((times J)ᶜ)).comp (Cap.block (L q) J).subtype

theorem selected_time (i : G) (mem : i ∈ times J) :
    pick ((times J)ᶜ) (L q (.inl i)) = 0 := by
  funext t
  have n : i ≠ t.val := fun h => Finset.mem_compl.mp t.property (h ▸ mem)
  change Cap.pulse G t.val i = 0
  simp [Cap.pulse,n]

theorem selected_frequency (j : ↥(tones J)) :
    pick ((times J)ᶜ) (L q (.inr j.val)) = (subFourier q (tones J) ((times J)ᶜ)).row j := by
  funext t
  change L q (.inr j.val) (Cap.pulse G t.val) = coeff q j.val t.val
  exact pulse_at q t.val j.val

theorem projected :
    LinearMap.range (project q J) =
      Submodule.span ℂ (Set.range (subFourier q (tones J) ((times J)ᶜ)).row) := by
  let rows := Submodule.span ℂ (Set.range (subFourier q (tones J) ((times J)ᶜ)).row)
  apply le_antisymm
  · rintro _ ⟨⟨f,hf⟩,rfl⟩
    change pick ((times J)ᶜ) f ∈ rows
    unfold Cap.block at hf
    refine Submodule.span_induction (p:=fun g _ => pick ((times J)ᶜ) g ∈ rows) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i,mem,rfl⟩
      cases i with
      | inl i =>
        rw [selected_time q J i ((time_mem J i).mpr mem)]
        exact rows.zero_mem
      | inr j =>
        let t : ↥(tones J) := ⟨j,(tone_mem J j).mpr mem⟩
        exact Submodule.subset_span ⟨t,(selected_frequency q J t).symm⟩
    · rw [map_zero]; exact rows.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]
      exact rows.add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact rows.smul_mem c ha
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have mem : L q (.inr j.val) ∈ Cap.block (L q) J :=
      Submodule.subset_span ⟨.inr j.val,(tone_mem J _).mp j.property,rfl⟩
    exact ⟨⟨_,mem⟩,selected_frequency q J j⟩

theorem row_count :
    Module.finrank ℂ (LinearMap.range (project q J)) =
      (subFourier q (tones J) ((times J)ᶜ)).rank := by
  rw [projected, ← Matrix.finrank_span_range_row]

end Cyc22.LengthInterface.Nonresonant.Marks
end
