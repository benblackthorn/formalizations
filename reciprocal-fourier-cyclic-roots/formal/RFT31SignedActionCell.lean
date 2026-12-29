module

public import RFT31SignedActionSelector
import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

theorem accepted_of_cells (i : Fin 29) (h : ∀ b : Bool, ∀ a : Fin 26, cell i b a.val) :
    accepted i := by
  rw [accepted,accept,decide_eq_true_eq]
  intro b j
  have he := h b ⟨j.val,ZMod.val_lt j⟩
  change cell i b (j.val : Time) at he
  rw [ZMod.natCast_zmod_val] at he
  exact he

theorem activeLabel : ∀ k, part (leader k) = k := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
