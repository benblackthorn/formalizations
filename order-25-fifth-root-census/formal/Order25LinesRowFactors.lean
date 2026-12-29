module

public import Order25LinesCycleFactors
public import Order25LinesWeighted
public import Order25LinesSilent
import Order25LinesEquivariant
import Order25LinesExtra
import Order25LinesCycleSizes

/-! Compute row-function factors for doubling and reflection. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels W)

namespace Spin

theorem drag_weight (c : Spin) :
    Nat.card (FixedBy c.drag) = Nat.card (Weighted c.r 1) :=
  Nat.card_congr (weightRead c.drag c.r 1 (fun w s => (one_mul (w.val (c.r s))).symm))

theorem tilt_weight (c : Spin) :
    Nat.card c.Tilt = Nat.card (Weighted c.r c.q.val) :=
  Nat.card_congr (weightRead (fun w => c.q.val • c.drag w) c.r c.q.val (fun _ _ => rfl))

theorem factors (c : Spin) (h : c.q.val ≠ 1) (L : Labels) (hs : Stable c.actor L) :
    (Nat.card (FixedBy c.drag) * (if c.q.val = -1 then Nat.card c.Double ^ 2 else 625)) *
      (if c.Extra L then 5 else 1) =
    mass c.actor L * ((Nat.card (FixedBy c.drag) * Nat.card c.Tilt) *
      (if c.q.val = -1 then (if c.r (c.r 1) = 1 then 25 else 1) else 5)) := by
  have t := c.ratio L hs
  change Nat.card (Held c.move) * Nat.card (c.Null L) =
    mass c.actor L * Nat.card (Held (c.gears L)) at t
  rwa [c.full_size h,c.correction L hs,c.gear_count,c.scale_size h L hs] at t

end Spin

theorem two_drag (q : Nonzero5) :
    Nat.card (FixedBy (spinTwo q).drag) = 5 :=
  (spinTwo q).drag_weight.trans ((Nat.card_congr (twoWeight 1 one_ne_zero)).trans field_size)

theorem two_tilt (q : Nonzero5) : Nat.card (spinTwo q).Tilt = 5 :=
  (spinTwo q).tilt_weight.trans
    ((Nat.card_congr (twoWeight q.val q.property)).trans field_size)

theorem two_double (q : Nonzero5) : Nat.card (spinTwo q).Double = 25 := by
  let p : W → W := fun w => (spinTwo q).drag ((spinTwo q).drag w)
  have e (w : W) (s : F) : (p w).val s = 1*w.val (mirror s) := by
    change w.val (2*(2*s)) = 1*w.val (-s)
    rw [one_mul,(by decide : ∀ x : F, 2*(2*x) = -x) s]
  exact (Nat.card_congr (weightRead p mirror 1 e)).trans (mirrorWeight_size 1 (Or.inl rfl))

theorem mirror_drag (q : Nonzero5) :
    Nat.card (FixedBy (spinMirror q).drag) = 25 :=
  (spinMirror q).drag_weight.trans (mirrorWeight_size 1 (Or.inl rfl))

theorem mirror_tilt (q : Nonzero5) (h : q.val ≠ 1) :
    Nat.card (spinMirror q).Tilt = if q.val = -1 then 25 else 1 := by
  rw [Spin.tilt_weight]
  by_cases hn : q.val = -1
  · rw [ite_eq_left hn]
    exact mirrorWeight_size _ (Or.inr hn)
  · rw [ite_eq_right hn]
    exact mirrorWeight_trivial _ ((spinMirror q).primitive h hn)

theorem mirror_double (q : Nonzero5) : Nat.card (spinMirror q).Double = 625 := by
  let p : W → W := fun w => (spinMirror q).drag ((spinMirror q).drag w)
  have e (w : W) : p w = w := by
    apply Subtype.ext
    funext s
    change w.val (-(-s)) = w.val s
    rw [neg_neg]
  exact (full_card p e).trans axes_size

end LegendrePairs.Order25.Lines.Orbit.Tame
