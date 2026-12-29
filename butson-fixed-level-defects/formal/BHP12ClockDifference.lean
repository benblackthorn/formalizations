module

public import BHP12ClockWords

public section

/- Product labels for actual clock words. First coordinate = action on the
   three nonidentity Klein elements, second = action on the second copy. -/
namespace Butson.DirectionLaw.Exceptional.Words

open Butson.DirectionLaw.Exceptional.Isolation

/-- Two-element additive label recording the involution in the second copy. -/
abbrev Bit := Fin 2
/-- Product of a ternary rotation label and a binary involution label. -/
abbrev Q := Phase × Bit

/-- Add the two components modulo three and modulo two respectively. -/
@[expose] def plus (a b : Q) : Q := (a.1 + b.1, a.2 + b.2)
/-- Neutral label for both parts of the clock action. -/
@[expose] def zeroQ : Q := (0,0)

/-- Difference of the unit labels at two clock sites in both components. -/
@[expose] def delta (i j b : F) : Q :=
  ((if b = i then 1 else 0) - (if b = j then 1 else 0),
   (if b = i then 1 else 0) - (if b = j then 1 else 0))

/-- Apply the identity or the third nontrivial Klein permutation according to the bit. -/
@[expose] def parity (c : Bit) (d : F) : F := if c = 0 then d else ray 3 d

/-- Record the rotation of the first copy's Klein elements and the second copy's parity. -/
@[expose] def Tagged (x : Box) (q : F → Q) : Prop :=
  carry x (fun b => (q b).1) ∧ ∀ b d : F, (x b).2 d = parity (q b).2 d

private theorem bit_add : ∀ a b : Bit, ∀ d : F,
    parity (a+b) d = parity a (parity b d) := by decide

theorem tagged_cross (t : F) {x y : Box} {p q : F → Q}
    (hx : Tagged x p) (hy : Tagged y q) :
    Tagged (cross t x y) (fun i => plus (p (i-t)) (q i)) := by
  obtain ⟨cx,bx⟩ := hx
  obtain ⟨cy,bY⟩ := hy
  constructor
  · intro i v d
    change (x (i-t)).1 ((y i).1 (ray v d)) =
      ray (turn ((p (i-t)).1 + (q i).1) v) ((x (i-t)).1 ((y i).1 d))
    rw [cy i v d, cx (i-t) _ _, turns]
  · intro i d
    change (x (i-t)).2 ((y i).2 d) = parity ((p (i-t)).2 + (q i).2) d
    rw [bY, bx, bit_add]

theorem tagged_mul {x y : Box} {p q : F → Q} (hx : Tagged x p) (hy : Tagged y q) :
    Tagged (mul x y) (fun i => plus (p i) (q i)) := by
  have z : ∀ i : F, i-0 = i := by decide
  have eq : cross 0 x y = mul x y := by
    funext i
    simp only [cross, mul, z]
  simpa only [eq, z] using tagged_cross 0 hx hy

theorem telescopes (i j k b : F) :
    plus (delta i j b) (delta j k b) = delta i k b := by
  have p : ∀ x y z : Phase, x-y+(y-z) = x-z := by decide
  have q : ∀ x y z : Bit, x-y+(y-z) = x-z := by decide
  simp only [plus, delta, p, q]

/- T⁻¹ has the p label at source 4. Thus T⁻² contributes p at 3 and 4.
   U T⁻² has first-copy list A,1,1,B⁻¹p,p and second list z,1,1,z,1. -/
/-- Zero-displacement product of the step of size two and two inverse unit steps. -/
def base : Box := cross 3 uBox (cross 4 tRev tRev)
/-- Inverse of the zero-displacement product, reversing the order of the steps. -/
def undoBase : Box := cross 3 (cross 1 tBox tBox) uRev

/-- Explicit local actions of that product at the five clock sites. -/
def displayed : Box := fun j =>
  (fun d => if j = 0 then Clock.row 1 3 4 2 d
            else if j = 3 then Clock.row 2 3 1 4 d
            else if j = 4 then Clock.row 2 1 4 3 d else d,
   fun d => if j = 0 then ray 3 d else if j = 3 then ray 3 d else d)

theorem literal : base = displayed := by
  apply box_ext
  decide

theorem acts : K base ∧ K undoBase := by
  have two := join wordT wordT
  have three := join wordR wordR
  rw [show (1 : F) + 1 = 2 by decide] at two
  rw [show (4 : F) + 4 = 3 by decide] at three
  have a := join wordU three
  have b := join two wordV
  rw [show (3 : F) + 2 = 0 by decide] at a b
  exact ⟨a, b⟩

theorem base_inverse : mul base undoBase = one ∧ mul undoBase base = one := by
  rw [literal]
  constructor <;> apply box_ext <;> decide

theorem base_tag : Tagged base (delta 0 3) := by
  rw [literal]
  constructor
  · unfold carry
    decide
  · decide

end Butson.DirectionLaw.Exceptional.Words
