module

public import BHP8ExternalPower

public section

/- Fourth powers remove the second quarter-turn. UV does NOT in
   general have tick zero modulo q. Remove that tick only by powering. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync.External
open Turn
variable {q : ℕ} [NeZero q] {h : 8 ∣ q} {S : Set (Wide q)}

omit [NeZero q] in
theorem take_fourth (p : Rules S) {X Y : Move} {k : ZMod q}
    (m : (X,Y,k) ∈ S) (e : fourth Y = id) :
    side false (fourth X) (k+(k+(k+k))) ∈ S := by
  have w := p.mul m (p.mul m (p.mul m m))
  change (fourth X,fourth Y,k+(k+(k+k))) ∈ S at w
  rw [e] at w
  exact w

theorem chart_first (p : Starts h S) : Whole First.chart (lane S false) := by
  obtain ⟨w,_,a⟩ := start_three p
  let k := (↑(w⁻¹) : ZMod q)
  have m := take_fourth p.toRules a (funext fun z => (quarter_fourth (1/3) z).2)
  change side false (fourth (D (-2/3) (-1/5))) (k+(k+(k+k))) ∈ S at m
  rw [First.letter] at m
  have u : On (-2/3,First.s) := first_angle.1
  exact zero_fourth p.toRules First.chart first_continuous u m first_angle.2.2

theorem chart_mirror (p : Starts h S) : Whole First.mirror (lane S false) := by
  have m := take_fourth p.toRules (start_one p) (funext fun z => (quarter_fourth (1/3) z).1)
  change side false (fourth (A (-2/3) (-1/5))) (1+(1+(1+1)) : ZMod q) ∈ S at m
  rw [First.other_letter] at m
  have u : On (-2/3,First.s) := first_angle.1
  exact zero_fourth p.toRules First.mirror mirror_continuous u m first_angle.2.2

theorem isolate_left (p : Starts h S) {X : Move} (d : Direct (-2/3) (-1/5) X) :
    (X,id,0) ∈ S :=
  First.both (lane S false) (lane_closed p.toRules false).mul (chart_first p) (chart_mirror p) d

theorem chart_second (p : Starts h S) : Whole Second.chart (lane S true) := by
  obtain ⟨w,_,a⟩ := start_three p
  let X := b₁.trans a₁
  have dx : Direct (-2/3) (-1/5) X := (direct_first _ _).comp (direct_second _ _)
  have m := p.mul (isolate_left p (Direct.back (J := X) dx)) (p.mul (start_one p) a)
  change (X.symm ∘ X,A 0 (1/3) ∘ D 0 (1/3),0+(1+(↑(w⁻¹) : ZMod q))) ∈ S at m
  rw [cancelL,zero_add,Second.product] at m
  have u : On (-7/9,Second.s) := second_angle.1
  exact zero_circle p.toRules true Second.chart second_continuous u
    (k := 1+(↑(w⁻¹) : ZMod q)) m second_angle.2.2

omit [NeZero q] in
theorem conjugates (p : Starts h S) :
    ∀ z ∈ lane S true, Second.pivot ∘ (z ∘ Second.pivot.symm) ∈ lane S true := by
  intro z hz
  change (id,z,0) ∈ S at hz
  let X := a₁.trans a₁
  let k : ZMod q := 1+1
  have m := p.mul (start_one p) (start_one p)
  change ((X : Move),(Second.pivot : Move),k) ∈ S at m
  have i := p.inv m X.symm Second.pivot.symm (cancelL X) (cancelR X)
    (cancelL Second.pivot) (cancelR Second.pivot)
  have a := p.mul m (p.mul hz i)
  change (X ∘ X.symm,Second.pivot ∘ (z ∘ Second.pivot.symm),k+(0+ -k)) ∈ S at a
  rw [cancelR,zero_add,add_neg_cancel] at a
  exact a

theorem isolate_right (p : Starts h S) {Y : Move} (d : Direct 0 (1/3) Y) :
    (id,Y,0) ∈ S :=
  Second.generate (lane S true) (lane_closed p.toRules true).mul (chart_second p) (conjugates p) d

end Butson.EightMoment.Rotation.Circles.Sync.External
