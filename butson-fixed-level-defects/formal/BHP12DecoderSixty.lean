module

public import BHP12DecoderPair
public import BHP12ModelOptimizer

public section

/- After A,B are fixed, the common input s ↦ 2s−1 fixes those
   two directions and rotates C,F,E,D. This is simultaneous. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Decoder
local notation "Z" => (ZMod 5)
theorem carry {π τ : Family 5} (d : Decoded π) (h : Related π τ) : Decoded τ := by
  rcases d with e | e | ⟨r,e⟩
  · exact Or.inl (joined e h)
  · exact Or.inr (Or.inl (joined e h))
  · exact Or.inr (Or.inr ⟨r,joined e h⟩)

/-- The family with the prescribed final three directions is equivalent to a listed model. -/
@[expose] def Good (x y z : Hue) : Prop := Decoded (chart x y z)

/-- Choose one of the first two normalized directions from a binary parameter. -/
@[expose] def low (a : Bool) : Hue := if a then .b else .a

/-- Sixty representative cases grouped by the first direction outside the initial pair. -/
structure Sixty : Prop where
  /-- All three remaining directions lie in the initial pair. -/
  flat : ∀ a b c : Bool, Good (low a) (low b) (low c)
  /-- Only the last remaining direction is the third one, with the preceding two from the pair. -/
  third : ∀ a b : Bool, Good (low a) (low b) .c
  /-- The middle remaining direction is the third one after a choice from the initial pair. -/
  second : ∀ (a : Bool) (z : Hue), Good (low a) .c z
  /-- The first remaining direction is the third one and the other two are arbitrary. -/
  headC : ∀ y z : Hue, Good .c y z

/-- Cycle the last four directions in the order C, F, E, D while fixing the first two. -/
private def roll : Hue → Hue
  | .a => .a
  | .b => .b
  | .c => .f
  | .f => .e
  | .e => .d
  | .d => .c

/-- Inverse cycle on the last four directions, fixing A and B. -/
private def prior : Hue → Hue
  | .a => .a
  | .b => .b
  | .c => .d
  | .d => .e
  | .e => .f
  | .f => .c

private theorem cancel (x : Hue) : roll (prior x) = x := by cases x <;> rfl

private theorem fixed (a : Bool) : roll (low a) = low a := by cases a <;> rfl

/-- Common affine change of input `s ↦ 2s−1` inducing the four-cycle of directions. -/
private def R : Equiv.Perm Z := fibre (unitAt 2 (by decide)) 4

private theorem rotates (x : Hue) : At (direction (roll x)) (direction x) R := by
  cases x with
  | a => exact ⟨unitAt 3 (by decide),3,by decide⟩
  | b => exact ⟨unitAt 2 (by decide),4,by decide⟩
  | c => exact ⟨unitAt 3 (by decide),3,by decide⟩
  | d => exact ⟨unitAt 4 (by decide),2,by decide⟩
  | e => exact ⟨unitAt 2 (by decide),4,by decide⟩
  | f => exact ⟨unitAt 4 (by decide),2,by decide⟩

private theorem spin {x y z : Hue} (h : Good x y z) : Good (roll x) (roll y) (roll z) := by
  change Decoded (chart (roll x) (roll y) (roll z))
  refine carry (π := chart x y z) h ?_
  apply pack _ _ R 1 0
  intro k
  change At (chart (roll x) (roll y) (roll z) k) (chart x y z (1*k+0)) R
  rw [one_mul,add_zero]
  rcases five k with e|e|e|e|e <;> subst k
  · exact rotates .a
  · exact rotates .b
  · exact rotates x
  · exact rotates y
  · exact rotates z

private theorem extend (P : Hue → Prop) (ha : P .a) (hb : P .b) (hc : P .c)
    (step : ∀ x, P x → P (roll x)) : ∀ x, P x := by
  have hf : P .f := step .c hc
  have he : P .e := step .f hf
  have hd : P .d := step .e he
  intro x
  cases x with
  | a => exact ha
  | b => exact hb
  | c => exact hc
  | d => exact hd
  | e => exact he
  | f => exact hf

theorem covers (h : Sixty) : ∀ x y z, Good x y z := by
  have last (a b : Bool) : ∀ z, Good (low a) (low b) z := by
    refine extend (fun z => Good (low a) (low b) z)
      (h.flat a b false) (h.flat a b true) (h.third a b) ?_
    intro z e
    have g := spin e
    rw [fixed,fixed] at g
    exact g
  have middle (a : Bool) : ∀ y z, Good (low a) y z := by
    refine extend (fun y => ∀ z, Good (low a) y z)
      (last a false) (last a true) (h.second a) ?_
    intro y e z
    have g := spin (e (prior z))
    rw [fixed,cancel] at g
    exact g
  refine extend (fun x => ∀ y z, Good x y z)
    (middle false) (middle true) h.headC ?_
  intro x e y z
  have g := spin (e (prior y) (prior z))
  rw [cancel,cancel] at g
  exact g

theorem via_sixty (h : Sixty) (π : Family 5) : Decoded π := by
  rcases chart_or_plain π with p | ⟨x,y,z,e⟩
  · exact Or.inl p
  · exact carry (covers h x y z) e

end Butson.DirectionLaw.Optimizer.Decoder
