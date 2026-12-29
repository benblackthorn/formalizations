module

public import Order25LinesSpin
public import Order25LinesFixedFibre

/-! Count the pieces of gauge data fixed by the action on the fibres. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (Labels W Data)

/-- Pair the row map s ↦ 2s with the fibre scale q. -/
@[expose]
def spinTwo (q : Nonzero5) : Spin where
  r := twice
  q := q
  zero := rfl
  moved := by decide
  cycle := by change ∀ s : F, 2*(2*(2*(2*s))) = s; decide

/-- Pair the row reflection s ↦ −s with the fibre scale q. -/
@[expose]
def spinMirror (q : Nonzero5) : Spin where
  r := mirror
  q := q
  zero := neg_zero
  moved := by decide
  cycle s := by change -(-(-(-s))) = s; rw [neg_neg,neg_neg]

theorem spinTwo_key (q : Nonzero5) (L : Labels) :
    Stable (spinTwo q).actor L ↔ ∀ k,
      _root_.Order25.RowIncidence.Geometry.normal
        (twice.trans (L (q.val*k)).val) = L k := by
  rw [stable_iff]
  simp only [spinTwo, Spin.actor, clock, add_zero]

theorem spinMirror_key (q : Nonzero5) (L : Labels) :
    Stable (spinMirror q).actor L ↔ ∀ k,
      _root_.Order25.RowIncidence.Geometry.normal
        (mirror.trans (L (q.val*k)).val) = L k := by
  rw [stable_iff]
  simp only [spinMirror, Spin.actor, clock, add_zero]

theorem size_prod (A B : Type) [Fintype A] [Fintype B] :
    Nat.card (A × B) = Nat.card A * Nat.card B := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod]

/-- The elements unchanged by the given self-map. -/
abbrev FixedBy {A : Type} (f : A → A) := {x : A // f x = x}
/-- Sections satisfying the recurrence d(k) = fₖ(d(b(k))) along the fibre map b. -/
abbrev Belt {A : Type} (b : F → F) (f : F → A → A) :=
  {d : F → A // ∀ k, f k (d (b k)) = d k}

namespace Spin

/-- Functions fixed by the row pullback multiplied by the fibre scale. -/
abbrev Tilt (c : Spin) := FixedBy (fun w : W => c.q.val • c.drag w)

/-- Multiply the fibre coefficient by the output scale determined by its direction. -/
@[expose]
def scale (c : Spin) (L : Labels) (k x : F) : F := c.gain L k * x

/-- Fixed normalized phase tables are sections for the recurrence induced by row pullback. -/
def fullRead (c : Spin) :
    Held c.move ≃ Belt c.key (fun _ => c.drag) where
  toFun x := ⟨x.val,fun k => congrFun x.property k⟩
  invFun x := ⟨x.val,funext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split fixed gauge data into the two row functions and a weighted recurrence on fibres. -/
def gearRead (c : Spin) (L : Labels) :
    Held (c.gears L) ≃ (FixedBy c.drag × c.Tilt) × Belt c.key (c.scale L) where
  toFun a := ((⟨a.val.1.1,congrArg (fun t : Data => t.1.1) a.property⟩,
              ⟨a.val.1.2,congrArg (fun t : Data => t.1.2) a.property⟩),
            ⟨a.val.2,fun k => congrArg (fun t : Data => t.2 k) a.property⟩)
  invFun z := ⟨((z.1.1.val,z.1.2.val),z.2.val),
    Prod.ext (Prod.ext z.1.1.property z.1.2.property) (funext z.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gear_count (c : Spin) (L : Labels) :
    Nat.card (Held (c.gears L)) =
      (Nat.card (FixedBy c.drag) * Nat.card c.Tilt) *
        Nat.card (Belt c.key (c.scale L)) := by
  rw [Nat.card_congr (c.gearRead L),size_prod,size_prod]

end Spin

end LegendrePairs.Order25.Lines.Orbit.Tame
