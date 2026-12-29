module

public import RFT41DirectRecurrence
public import RFRankOneEuler
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

universe u v

/-- The label subtype and the kernel wall live in the same two
universes as the original type of labels and the ambient space. -/
abbrev Within (m : ℕ) : Prop :=
  ∀ (I : Type u) (E : Type v) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : I → Dual ℂ E), Fintype.card I ≤ m → Formula L

theorem within_zero : Within.{u,v} 0 := by
  intro I E _ _ _ _ _ L hc he hn w hw P
  have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨P.j⟩
  exact ((not_lt_of_ge hc) hp).elim

theorem within_succ (m : ℕ) (ih : Within.{u,v} m) : Within.{u,v} (m + 1) := by
  intro I E _ _ _ _ _ L hc he hn w hw P
  have hp := wall_rank P.j (hn P.j)
  by_cases h₁ : finrank ℂ E = 1
  · let : Nonempty I := ⟨P.j⟩
    exact (RankOne.base w h₁ hn).2 P
  have h₂ : 1 < finrank ℂ E := by omega
  let : Nontrivial I :=
    Fintype.one_lt_card_iff_nontrivial.mp (h₂.trans_le (span_dimension he))
  obtain ⟨d, hd⟩ := exists_ne P.j
  by_cases hs : rows L (Finset.univ.erase d) = ⊤
  · have ho : Fintype.card (Old d) ≤ m := by
      rw [← old_size d] at hc
      exact Nat.le_of_succ_le_succ hc
    exact spanning P d hs hd.symm hn h₂ hw
      (ih (Old d) E (old L d) ho)
      (fun _ => ih (Old d) (Wall L d) (sliced L d) ho)
  · exact nonspanning P d he hs hd.symm hw

theorem within_all (m : ℕ) : Within.{u,v} m := by
  induction m with
  | zero => exact within_zero
  | succ m ih => exact within_succ m ih

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
