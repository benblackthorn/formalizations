module

public import BHP6DitaBoard
import BHP6DitaPrinted
import BHP6PackedRealDefect

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open BHMain.Exceptional
open BHT11Prime.MarkCut

variable {K : Type} [Field K]

theorem same_span (σ : K →+* ℂ) (c : ℂ) :
    Submodule.span K (velocities σ c) = marked (space σ (board c)) o o := by
  let L := marked (space σ (board c)) o o
  have same : velocities σ c = (↑L : Set (Matrix Site Site K)) := by
    apply Set.ext
    intro X
    exact (mem_marked (space σ (board c)) o o X).symm
  rw [same]
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hx => hx)
  · exact fun _ hx => Submodule.subset_span hx

theorem same_dimension (σ : K →+* ℂ) (c : ℂ) :
    defect σ c = held σ (board c) o o :=
  congrArg (fun L : Submodule K (Matrix Site Site K) => Module.finrank K ↥L) (same_span σ c)

theorem physical_defects (c : ℂ) (hc : ‖c‖ = 1) :
    defect ofRealHom c = 4 ∧
    ∀ n : ℕ, 0 < n → c^n = 1 →
      defect (Rat.castHom ℂ) c = if c^4 = 1 then 4 else 1 := by
  refine ⟨BHP6.SignedBase.printed_real_defect c hc, ?_⟩
  intro n hn h
  rw [same_dimension (Rat.castHom ℂ)]
  exact printed_rational c hc ⟨n, hn, h⟩

theorem solution : statement := by
  intro c hc
  obtain ⟨re, rat⟩ := physical_defects c hc
  exact ⟨re, fun ⟨n, hn, h⟩ => rat n hn h⟩

end BHP6.Dita
