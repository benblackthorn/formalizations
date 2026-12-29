module

public import Order25LinesSpin
public import Order25LinesFixedFibre
public import Order25RowOffsets
import Order25LinesReynolds
import Order25LinesFixedLinear

/-! Compare the sizes of invariant spaces for an equivariant map and its kernel. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels W Data shear read read_ray)
open Order25.RowIncidence.Geometry.Offsets (Gauge Space descend descend_mk)

namespace Spin

theorem shear_at (L : Labels) (a : Data) (k s : F) :
    (shear (read L) a k).val s =
      a.1.1.val s + k*a.1.2.val s - a.2 k * (L k).val s := by
  rw [← read_ray L k]; rfl

theorem move_four (c : Spin) (d : F → W) :
    c.move (c.move (c.move (c.move d))) = d := by
  funext k
  apply Subtype.ext
  funext s
  change (d (c.key (c.key (c.key (c.key k))))).val
    (c.r (c.r (c.r (c.r s)))) = (d k).val s
  rw [c.fourth,c.cycle]

theorem gears_four (c : Spin) (L : Labels) (hs : Stable c.actor L) (a : Data) :
    c.gears L (c.gears L (c.gears L (c.gears L a))) = a := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · apply Subtype.ext
    funext s
    change a.1.1.val (c.r (c.r (c.r (c.r s)))) = a.1.1.val s
    rw [c.cycle]
  · apply Subtype.ext
    funext s
    change c.q.val*(c.q.val*(c.q.val*(c.q.val*
      a.1.2.val (c.r (c.r (c.r (c.r s))))))) = a.1.2.val s
    rw [c.cycle]
    exact c.fourth _
  · funext k
    change c.gain L k * (c.gain L (c.key k) * (c.gain L (c.key (c.key k)) *
      (c.gain L (c.key (c.key (c.key k))) *
      a.2 (c.key (c.key (c.key (c.key k))))))) = a.2 k
    rw [c.fourth,← mul_assoc,← mul_assoc,← mul_assoc]
    have e := c.gain_lap L hs k
    simp only [← mul_assoc] at e
    rw [e,one_mul]

theorem map_shear (c : Spin) (L : Labels) (hs : Stable c.actor L) (a : Data) :
    shear (read L) (c.gears L a) = c.move (shear (read L) a) := by
  funext k
  apply Subtype.ext
  funext s
  change (shear (read L) (c.gears L a) k).val s =
    (shear (read L) a (c.key k)).val (c.r s)
  rw [shear_at,shear_at,c.edge L hs k s]
  change a.1.1.val (c.r s) + k*(c.q.val*a.1.2.val (c.r s)) -
    (c.gain L k*a.2 (c.key k))*(L k).val s =
    a.1.1.val (c.r s) + c.key k*a.1.2.val (c.r s) -
      a.2 (c.key k)*(c.gain L k*(L k).val s)
  unfold key
  ring

theorem gauge_ok (c : Spin) (L : Labels) (hs : Stable c.actor L) :
    ∀ d, d ∈ Gauge L → c.move d ∈ Gauge L := by
  rintro d ⟨a,rfl⟩
  exact ⟨c.gears L a,c.map_shear L hs a⟩

theorem move_at (c : Spin) (d : F → W) (k s : F) :
    (c.move d k).val s =
      (d (clock c.actor k)).val (c.actor.1 s) -
      (d (clock c.actor k)).val (c.actor.1 0) := by
  rw [c.clock_key]
  change (d (c.key k)).val (c.r s) =
    (d (c.key k)).val (c.r s) - (d (c.key k)).val (c.r 0)
  have h : (d (c.key k)).val 0 = 0 := (d _).property
  rw [c.zero,h,sub_zero]

theorem at_kernel (L : Labels) (d : F → W) :
    (Gauge L).mkQ d = 0 ↔ ∃ a, shear (read L) a = d := by
  have h : (Gauge L).mkQ d = (Gauge L).mkQ 0 ↔ d - 0 ∈ Gauge L := by
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  rw [map_zero,sub_zero] at h
  exact h

attribute [local instance] offsetFinite

theorem ratio (c : Spin) (L : Labels) (hs : Stable c.actor L) :
    Nat.card (Held c.move) * Nat.card (Silent (c.gears L) (shear (read L))) =
      mass c.actor L * Nat.card (Held (c.gears L)) := by
  let : Fintype (Space L) := offsetFinite (read L)
  let ok := c.gauge_ok L hs
  rw [mass_fixed c.actor L c.move ok c.move_at]
  exact fixed_exact (c.gears L) c.move (descend L c.move ok)
    (shear (read L)) (Gauge L).mkQ (c.gears_four L hs) c.move_four
    (c.map_shear L hs) (fun d => (descend_mk L c.move ok d).symm)
    (Gauge L).mkQ_surjective (at_kernel L)

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
