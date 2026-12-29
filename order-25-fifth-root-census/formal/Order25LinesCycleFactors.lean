module

public import Order25LinesCycles
import Order25LinesSilent
import Order25LinesCycleSizes

/-! Count normalized row functions subject to a scaling constraint. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels W)

namespace Spin

theorem drag_four (c : Spin) (w : W) : c.drag (c.drag (c.drag (c.drag w))) = w := by
  apply Subtype.ext
  funext s
  change w.val (c.r (c.r (c.r (c.r s)))) = w.val s
  rw [c.cycle]

theorem primitive (c : Spin) (h : c.q.val ≠ 1) (hn : c.q.val ≠ -1) :
    c.q.val = 2 ∨ c.q.val = 3 :=
  (by decide : ∀ q : F, q ≠ 0 → q ≠ 1 → q ≠ -1 → q = 2 ∨ q = 3)
    _ c.q.property h hn

/-- The normalized row functions fixed after two applications of the row substitution. -/
abbrev Double (c : Spin) := FixedBy (fun w : W => c.drag (c.drag w))

theorem full_size (c : Spin) (h : c.q.val ≠ 1) :
    Nat.card (Held c.move) = Nat.card (FixedBy c.drag) *
      (if c.q.val = -1 then Nat.card c.Double ^ 2 else 625) := by
  rw [Nat.card_congr c.fullRead]
  change Nat.card (Stride c.q.val (fun _ => c.drag)) = _
  by_cases hn : c.q.val = -1
  · rw [ite_eq_left hn,hn,paired_size,pow_two]
  · rw [ite_eq_right hn]
    exact (quartet_size _ (c.primitive h hn) (fun _ => c.drag) c.drag_four).trans
      (by rw [axes_size])

theorem scale_four (c : Spin) (L : Labels) (hs : Stable c.actor L) (x : F) :
    c.scale L 1 (c.scale L c.q.val (c.scale L (c.q.val*c.q.val)
      (c.scale L (c.q.val*(c.q.val*c.q.val)) x))) = x := by
  have e := c.gain_lap L hs 1
  unfold key at e
  rw [mul_one] at e
  unfold scale
  simp only [← mul_assoc] at e ⊢
  rw [e,one_mul]

theorem scale_zero (c : Spin) (L : Labels) :
    Nat.card (FixedBy (c.scale L 0)) = 1 :=
  (scalar_card (c.gain L 0)).trans (ite_eq_right (c.gain_origin L))

theorem scale_pair (c : Spin) (L : Labels) (hs : Stable c.actor L)
    (hn : c.q.val = -1) (k : F) :
    Nat.card (PairAt (c.scale L) k) = if c.r (c.r 1) = 1 then 5 else 1 := by
  have step (z : F) : c.key z = -z := by rw [key,hn,neg_one_mul]
  have back : c.key (c.key k) = k := by simp only [step,neg_neg]
  have e := c.edge L hs (c.key k) (c.r 1)
  rw [back] at e
  change (L k).val (c.r (c.r 1)) = c.gain L (c.key k)*c.gain L k at e
  rw [step,mul_comm] at e
  have test : c.gain L k*c.gain L (-k) = 1 ↔ c.r (c.r 1) = 1 := by
    rw [← e]
    exact ⟨fun a => (L k).val.injective (a.trans (L k).property.2.symm),
      fun a => (congrArg (L k).val a).trans (L k).property.2⟩
  have eq : (fun x => c.scale L k (c.scale L (-k) x)) =
      fun x => (c.gain L k*c.gain L (-k))*x := by
    funext x
    exact (mul_assoc _ _ _).symm
  unfold PairAt
  rw [eq,scalar_card]
  by_cases ht : c.r (c.r 1) = 1
  · rw [ite_eq_left (test.mpr ht),ite_eq_left ht]
  · rw [ite_eq_right (fun t => ht (test.mp t)),ite_eq_right ht]

theorem scale_size (c : Spin) (h : c.q.val ≠ 1) (L : Labels) (hs : Stable c.actor L) :
    Nat.card (Belt c.key (c.scale L)) =
      if c.q.val = -1 then (if c.r (c.r 1) = 1 then 25 else 1) else 5 := by
  change Nat.card (Stride c.q.val (c.scale L)) = _
  by_cases hn : c.q.val = -1
  · rw [ite_eq_left hn,hn,paired_size,c.scale_zero,c.scale_pair L hs hn 1,
      c.scale_pair L hs hn 2]
    by_cases hr : c.r (c.r 1) = 1 <;> simp [hr]
  · rw [ite_eq_right hn,quartet_size _ (c.primitive h hn) _ (c.scale_four L hs),
      c.scale_zero,field_size,one_mul]

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
