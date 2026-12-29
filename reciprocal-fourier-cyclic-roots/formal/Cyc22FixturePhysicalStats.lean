module

public import Cyc22FixturePhysicalShore

public section

/- The parity map has values 0 and 11. Two labels have the same
key iff they have the same double. Thus each doubly occupied key
contributes exactly one to the width minus the occupied count. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Number of sites yielding a specified value upon multiplication by eleven. -/
@[expose] def layerSize (w : Shore) (b : G) : ℕ := (w.filter fun x => 11*x=b).card
/-- Maximum of the layer counts at zero and eleven. -/
@[expose] def longSize (w : Shore) : ℕ := max (layerSize w 0) (layerSize w 11)
/-- Loss in cardinality on doubling all cyclic sites. -/
@[expose] def overlaps (w : Shore) : ℕ := w.card - (w.image fun x => 2*x).card

theorem parity_key : ∀ x : G, (11*x=0 ↔ x.val%2=0) ∧
    (11*x=11 ↔ x.val%2=1) := by decide

private theorem unit_odd : ∀ a e : G, e*a=1 → 11*a=11 := by decide

private theorem layer_move {a e : G} (ha : e*a=1) (w : Shore) (b c : G) :
    layerSize (w.image (move a c)) (b+11*c) = layerSize w b := by
  have bit (x : G) : 11*move a c x = 11*x+11*c := by
    rw [move,mul_add,← mul_assoc,unit_odd a e ha]
  have eq : ((w.image (move a c)).filter fun y => 11*y=b+11*c) =
      (w.filter fun x => 11*x=b).image (move a c) := by
    apply Finset.ext
    intro y
    constructor
    · intro hy
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      rw [bit] at hb
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hx,add_right_cancel hb⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hm,rfl⟩,
        by rw [bit,hb]⟩
  unfold layerSize
  rw [eq, Finset.card_image_of_injective _ (move_injective ha c)]

theorem long_move {a e : G} (ha : e*a=1) (w : Shore) (c : G) :
    longSize (w.image (move a c)) = longSize w := by
  have he := layer_move ha w 0 c
  have ho := layer_move ha w 11 c
  have half : ∀ y : G, 11*y=0 ∨ 11*y=11 := by decide
  unfold longSize
  rcases half c with hc|hc
  · rw [hc,add_zero] at he ho
    rw [he,ho]
  · rw [hc,zero_add] at he
    rw [hc,show (11 : G)+11=0 by decide] at ho
    rw [he,ho,max_comm]

theorem overlaps_move {a e : G} (ha : e*a=1) (w : Shore) (c : G) :
    overlaps (w.image (move a c)) = overlaps w := by
  have eq : ((w.image (move a c)).image fun y => 2*y) =
      (w.image fun x => 2*x).image (move a (2*c)) := by
    rw [Finset.image_image,Finset.image_image]
    apply congrArg (fun f : G → G => w.image f)
    funext x
    change 2*(a*x+c) = a*(2*x)+2*c
    ring
  unfold overlaps
  rw [eq, Finset.card_image_of_injective _ (move_injective ha c),
    Finset.card_image_of_injective _ (move_injective ha (2*c))]

/-- The only statistics bridge needed if the original owner uses
different parity masks or intersection-based double counts. -/
@[expose] def Reads (m d : Stat) : Prop :=
  ∀ w : Shore, w.card = 9 → m w = longSize w ∧ d w = overlaps w

theorem Motion.profile {m d : Stat} (r : Reads m d) {w : Shore} {X : Nine}
    (hx : Function.Injective X) (hw : Motion w X) :
    w.card=9 ∧ m w=longSize (base X) ∧ d w=overlaps (base X) := by
  obtain ⟨a,c,e,ha,rfl⟩ := (motion_image hx).mp hw
  have size := image9_count hx ha c
  obtain ⟨hm,hd⟩ := r _ size
  refine ⟨size,hm.trans ?_,hd.trans ?_⟩
  · rw [image9_base,long_move ha]
  · rw [image9_base,overlaps_move ha]

end Cyc22.Eleven.Fixture.Transport.Cover
end
