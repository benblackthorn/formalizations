module

import RFT31NineCompose
public import RFT31SignedActionRows

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster renaming toggle_twice → toggleCancel

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {x : Point}

theorem composeView (g k : Frame) (hn : ∀ b j, x b j ≠ 0) :
    view k (view g x) = view (compose g k) x := by
  funext b
  rw [view,view,view,actRow _ _ _ _ _ _ (hn _ _), toggleCompose]

theorem plainView (h : ∀ b, x b 0 = 1) : view plainFrame x = x := by
  funext b
  have hb : toggle false b = b := by cases b <;> rfl
  change sample 1 0 false (x (toggle false b)) = x b
  rw [hb,unitRowAction (h b)]

theorem inverseView (g : Frame) (h : ∀ b, x b 0 = 1) (hn : ∀ b j, x b j ≠ 0) :
    view (inverse g) (view g x) = x := by
  funext b
  let c := toggle g.swap b
  change sample g.time⁻¹ (undoShift g.time (g.shift c) (g.rev c)) (g.rev c)
    (sample g.time (g.shift c) (g.rev c) (x (toggle g.swap (toggle g.swap b)))) = x b
  rw [toggleCancel]
  exact undoRow _ _ _ (h b) (hn b _)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
