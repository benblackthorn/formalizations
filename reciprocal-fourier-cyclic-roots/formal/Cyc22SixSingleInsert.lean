module

public import Cyc22SixSinglePhysical
public import Cyc22SixSingleResolve
public import Cyc22SevenFitInsert

/-! Insert exactly one minority column in physical coordinates. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The entire majority layer is present, together with both specified
minority labels. The second label will have coefficient zero. -/
@[expose] def RowsAt (U : Shore) (M : Finset F) (α : Fin 2) (y k : F) : Prop :=
  k ≠ 0 ∧ M.card = 6 ∧ y ∈ M ∧
    (∀ r ∈ M, c22ActualSiteAtCRT α r ∈ U) ∧
    c22ActualSiteAtCRT (opposite α) y ∈ U ∧
    c22ActualSiteAtCRT (opposite α) (y+k) ∈ U

/-- Offsets in D and only those offsets have the smaller parity. -/
@[expose] def ColumnsAt (V : Shore) (D : Finset F) (β : Fin 2) (z l : F) : Prop :=
  l ≠ 0 ∧ D.card = 4 ∧ 0 ∉ D ∧ l ∉ D ∧
    (∀ w : F, w ≠ 0 → w ≠ l → ∃ j ∈ V, c22ActualSiteResidue j - z = w) ∧
    ∀ j ∈ V, c22ActualSiteResidue j - z ≠ 0 ∧ c22ActualSiteResidue j - z ≠ l ∧
      digit D (c22ActualSiteResidue j - z) = colourBit β (c22ActualSiteParity j)

/-- Additional site on the opposite parity at the chosen hole. -/
@[expose] def extra (β : Fin 2) (z l : F) (e : Bool) : Fin 22 :=
  c22ActualSiteAtCRT (opposite β) (z + hole e l)

theorem extra_read (β : Fin 2) (z l : F) (e : Bool) :
    c22ActualSiteParity (extra β z l e) = opposite β ∧
    c22ActualSiteResidue (extra β z l e) - z = hole e l := by
  rw [extra, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

theorem attach {q : C22ProjectiveRoot} {U V : Shore} {M D : Finset F}
    {α β : Fin 2} {y k z l : F} {C : F → ℂ} {b : ℂ} {e : Bool}
    (hp : (U,V) ∈ positiveSites q 8 9) (hr : RowsAt U M α y k)
    (hc : ColumnsAt V D β z l) (ho : OldEquations q M D y k l C b)
    (hs : Spectrum q M D y k l e) :
    extra β z l e ∉ V ∧ (U,insert (extra β z l e) V) ∈ positiveSites q 8 10 := by
  obtain ⟨_, _, hy, hr', hj, _⟩ := hr
  obtain ⟨hl, _, hd₀, hd₁, _, hv⟩ := hc
  obtain ⟨hpar, hoff⟩ := extra_read β z l e
  have hnew : extra β z l e ∉ V := by
    intro hm
    obtain ⟨h₀, h₁, _⟩ := hv _ hm
    cases e
    · exact h₀ hoff
    · exact h₁ hoff
  have hd : hole e l ∉ D := by cases e; exact hd₀; exact hd₁
  obtain ⟨hold, hhit⟩ := force_signal hl ho hs hd
  refine ⟨hnew, (insert_deleted q U V hp _ hnew ?_).2⟩
  refine physical_loss q U _ M α β y z C hy hr' hj ?_
  intro j hm
  rcases Finset.mem_insert.mp hm with hj' | hj'
  · subst j
    rw [hoff, hhit, hpar, colourBit, ite_eq_right (opposite_ne β)]
  obtain ⟨h₀, h₁, hcol⟩ := hv j hj'
  exact (hold _ h₀ h₁).trans hcol

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
