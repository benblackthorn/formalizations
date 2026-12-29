module

public import BHP8TurnClosed
public import BHP8MirrorFrame

public section

/- Concrete saturation at the synchronized generators. There are
   no free circle, eigenvalue or dense-orbit premises in either result. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Turn

private theorem c2 : Continuous (fun x : Point => x.2.1) :=
  continuous_fst.comp continuous_snd
private theorem c3 : Continuous (fun x : Point => x.2.2) :=
  continuous_snd.comp continuous_snd

theorem first_continuous : Continuous First.chart.xyz := by
  have m : Continuous (fun x : Point => (-5/24)*x.2.1+First.s*First.w*x.2.2) :=
    (continuous_const.mul c2).add (continuous_const.mul c3)
  change Continuous First.make
  exact m.prodMk ((continuous_fst.add (m.div_const 5)).prodMk
    ((continuous_const.mul c2).add (continuous_const.mul c3)))

theorem mirror_continuous : Continuous First.mirror.xyz := by
  have h : Continuous First.swap := c2.prodMk (continuous_fst.prodMk c3.neg)
  exact h.comp first_continuous

theorem second_continuous : Continuous Second.chart.xyz := by
  change Continuous Second.make
  exact ((continuous_fst.add (continuous_const.mul c2)).sub (continuous_const.mul c3)).prodMk
    (((continuous_fst.sub c2).add (continuous_const.mul c3)).prodMk
      ((continuous_fst.sub c2).sub (continuous_const.mul c3)))

/-- Compose a point transformation four times to remove an order-four component. -/
@[expose] def fourth (g : Point → Point) := g ∘ (g ∘ (g ∘ g))

theorem fourth_along {c t : ℝ} (s : Frame c t) (x : P) :
    along s (orbit x 4) = fourth (along s x) := by
  change along s (times (times (times (times (1,0) x) x) x) x) = _
  rw [along_times,along_times,along_times,along_times,along_one]; rfl

variable {S : Set (Point → Point)}

end Butson.EightMoment.Rotation.Circles.Turn
