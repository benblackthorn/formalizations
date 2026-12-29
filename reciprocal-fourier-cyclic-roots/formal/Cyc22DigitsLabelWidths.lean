module

public import Cyc22DigitsLabelPascal
public import Cyc22SquareFullWeight
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Tie

open C22Incidence

private theorem side_le {U : Shore} {n : ℕ} (s : Fin 2)
    (f : Fin n → ↥U) (hi : Function.Injective f)
    (hp : ∀ i, c22ActualSiteParity (f i).val = s) :
    n ≤ (keys U s).card := by
  let g : Fin n → ↥(side U s) :=
    fun i => ⟨(f i).val,Finset.mem_filter.mpr ⟨(f i).property,hp i⟩⟩
  have hg : Function.Injective g :=
    fun _ _ h => hi (Subtype.ext (congrArg (fun j : ↥(side U s) => j.val) h))
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin,Fintype.card_coe] at h
  rw [key_count]
  exact h

theorem sizes {U : Shore} (S : Split (p := 11) U) :
    S.a = (keys U 0).card ∧ S.b = (keys U 1).card := by
  have hx := side_le (U := U) 0 (fun i : Fin S.a => S.e (Sum.inl i))
    (fun _ _ h => Sum.inl.inj (S.e.injective h)) (fun i => Fin.ext (S.even i))
  have hy := side_le (U := U) 1 (fun i : Fin S.b => S.e (Sum.inr i))
    (fun _ _ h => Sum.inr.inj (S.e.injective h)) (fun i => Fin.ext (S.odd i))
  have he := S.card.trans (key_total U).symm
  exact ⟨le_antisymm hx (le_of_not_gt fun h => (add_lt_add_of_lt_of_le h hy).ne he),
    le_antisymm hy (le_of_not_gt fun h => (add_lt_add_of_le_of_lt hx h).ne he)⟩

theorem smaller (U : Shore) :
    min (keys U 0).card (keys U 1).card = bandMinority U := by
  rw [bandMinority,← key_total,← key_majority]
  rcases le_total (keys U 0).card (keys U 1).card with h|h
  · rw [min_eq_left h,max_eq_right h,Nat.add_sub_cancel]
  · rw [min_eq_right h,max_eq_left h,Nat.add_comm,Nat.add_sub_cancel]

end C22Digits.Tie

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
