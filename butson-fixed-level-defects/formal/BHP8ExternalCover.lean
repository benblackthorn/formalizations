module

public import BHP8ExternalIsolate

import BHP8SyncModel

public section

/- The tag is the whole inverse-unit tick, not a second independent
   four-element variable. One synchronized U advances the tick by one. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync.External
variable {q : ℕ} [NeZero q] {h : 8 ∣ q} {S : Set (Wide q)}

theorem unit_tick (p : Starts h S) : (id,id,1) ∈ S := by
  have f := isolate_left p (Direct.back (J := a₁) (direct_first _ _))
  have g := isolate_right p (Direct.back (J := a₂) (direct_first _ _))
  have m := p.mul f (p.mul g (start_one p))
  change (a₁.symm ∘ a₁,a₂.symm ∘ a₂,(0+(0+1) : ZMod q)) ∈ S at m
  rw [cancelL,cancelL,zero_add,zero_add] at m
  exact m

theorem every_tick (p : Starts h S) (k : ZMod q) : (id,id,k) ∈ S := by
  have walk (n : ℕ) : (id,id,(n : ZMod q)) ∈ S := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact p.one
    | succ n ih =>
      rw [Nat.cast_succ]
      exact p.mul ih (unit_tick p)
  simpa only [ZMod.natCast_zmod_val] using walk k.val

theorem cover (p : Starts h S) {X Y : Move}
    (f : Direct (-2/3) (-1/5) X) (g : Direct 0 (1/3) Y) (k : ZMod q) :
    (X,Y,k) ∈ S := by
  have m := p.mul (isolate_left p f) (p.mul (isolate_right p g) (every_tick p k))
  rw [zero_add,zero_add] at m
  exact m

end Butson.EightMoment.Rotation.Circles.Sync.External
