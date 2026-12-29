module

public import BHP12ModelWords

public section

/- Eight literal unit-one tests. The checked data per row consist of
   one starting difference, ten local differences and a final digit.
   The full group and the 625-element permutation are never enumerated. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer
local notation "Z" => (ZMod 5)
/-- Six permutations of the quintic sites fixing zero and one individually. -/
inductive Hue where
  | a | b | c | d | e | f

/-- Evaluate a five-entry list at the indicated residue. -/
@[expose] def list5 {α : Type} (v w x y z : α) (i : Z) : α :=
  if i = 0 then v else if i = 1 then w else if i = 2 then x
  else if i = 3 then y else z

/-- Map of the quintic sites for a chosen normalized permutation label. -/
@[expose] def colour : Hue → Z → Z
  | .a => list5 0 1 2 3 4
  | .b => list5 0 1 2 4 3
  | .c => list5 0 1 3 2 4
  | .d => list5 0 1 3 4 2
  | .e => list5 0 1 4 2 3
  | .f => list5 0 1 4 3 2

/-- Label of the inverse permutation, exchanging the two three-cycles. -/
@[expose] def dual : Hue → Hue
  | .d => .e
  | .e => .d
  | hue => hue

/-- Normalized site permutation with inverse specified by its dual label. -/
@[expose] def direction (hue : Hue) : Equiv.Perm Z where
  toFun := colour hue
  invFun := colour (dual hue)
  left_inv := by
    change ∀ i : Z, colour (dual hue) (colour hue i) = i
    cases hue <;> decide
  right_inv := by
    change ∀ i : Z, colour hue (colour (dual hue) i) = i
    cases hue <;> decide

/-- Eight representative arrangements used to bound the cyclic order. -/
inductive Test where
  | aabab | aaabc | abccb | abbcc | bacea | bacfa | bcdfe | bcdef

/-- The five normalized permutation labels of each representative arrangement. -/
@[expose] def listAt : Test → Z → Hue
  | .aabab => list5 (α := Hue) .a .a .b .a .b
  | .aaabc => list5 (α := Hue) .a .a .a .b .c
  | .abccb => list5 (α := Hue) .a .b .c .c .b
  | .abbcc => list5 (α := Hue) .a .b .b .c .c
  | .bacea => list5 (α := Hue) .b .a .c .e .a
  | .bacfa => list5 (α := Hue) .b .a .c .f .a
  | .bcdfe => list5 (α := Hue) .b .c .d .f .e
  | .bcdef => list5 (α := Hue) .b .c .d .e .f

/-- Quintic block family assigned to one of the eight tests. -/
@[expose] def model (r : Test) : Family 5 := fun k => direction (listAt r k)

/-- Initial mode whose iterates test the order of the identity-twist action. -/
@[expose] def probe : Address := (0,4,4,4)

/-- Starting address with step four and the indicated difference of two block values. -/
private def point (π : Family 5) (k x y : Z) : Address :=
  (x,k,4,π k x - π k y)

private theorem edge (π : Family 5) {k l x y z : Z} (hk : k-4=l)
    (e : π l x-π l y = π l y-π l z) :
    turn π (point π k x y) = point π l y z := by
  unfold point
  rw [turn_rule,sub_sub_cancel,Equiv.symm_apply_apply,hk,e]

private theorem step_after (π : Family 5) {n : ℕ} {x y : Address}
    (h : (turn π)^[n] probe = x) (e : turn π x = y) :
    (turn π)^[n+1] probe = y := by
  have slide (m : ℕ) (z : Address) :
      (turn π)^[m] (turn π z) = turn π ((turn π)^[m] z) := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih => exact ih (turn π z)
  exact (slide n probe).trans ((congrArg (turn π) h).trans e)

/-- Successive equal differences along a prescribed orbit of the five block permutations. -/
private def Track (π : Family 5) (a b c d e f g h i j : Z) : Prop :=
  π 4 0 - π 4 1 = 4 ∧
  π 0 0 - π 0 1 = π 0 1 - π 0 a ∧
  π 1 1 - π 1 a = π 1 a - π 1 b ∧
  π 2 a - π 2 b = π 2 b - π 2 c ∧
  π 3 b - π 3 c = π 3 c - π 3 d ∧
  π 4 c - π 4 d = π 4 d - π 4 e ∧
  π 0 d - π 0 e = π 0 e - π 0 f ∧
  π 1 e - π 1 f = π 1 f - π 1 g ∧
  π 2 f - π 2 g = π 2 g - π 2 h ∧
  π 3 g - π 3 h = π 3 h - π 3 i ∧
  π 4 h - π 4 i = π 4 i - π 4 j ∧ i ≠ 0

private theorem read (π : Family 5) (a b c d e f g h i j : Z)
    (cert : Track π a b c d e f g h i j) :
    (turn π)^[10] probe ≠ probe := by
  unfold Track at cert
  obtain ⟨v,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,last⟩ := cert
  have k0 : (4 : Z)-4=0 := by decide
  have k1 : (0 : Z)-4=1 := by decide
  have k2 : (1 : Z)-4=2 := by decide
  have k3 : (2 : Z)-4=3 := by decide
  have k4 : (3 : Z)-4=4 := by decide
  have p0 : (turn π)^[0] probe = point π 4 0 1 := by
    change ((0,4,4,4) : Address) = (0,4,4,π 4 0-π 4 1)
    rw [v]
  have p1 := step_after π p0 (edge π k0 u1)
  have p2 := step_after π p1 (edge π k1 u2)
  have p3 := step_after π p2 (edge π k2 u3)
  have p4 := step_after π p3 (edge π k3 u4)
  have p5 := step_after π p4 (edge π k4 u5)
  have p6 := step_after π p5 (edge π k0 u6)
  have p7 := step_after π p6 (edge π k1 u7)
  have p8 := step_after π p7 (edge π k2 u8)
  have p9 := step_after π p8 (edge π k3 u9)
  have p10 := step_after π p9 (edge π k4 u10)
  intro wrong
  exact last (congrArg (fun z : Address => z.1) (p10.symm.trans wrong))

theorem no_ten (r : Test) : (turn (model r))^[10] probe ≠ probe := by
  cases r with
  | aabab => exact read (model .aabab) 2 3 1 4 0 1 2 4 1 3 (by unfold Track; decide)
  | aaabc => exact read (model .aaabc) 2 3 4 2 3 4 0 1 2 0 (by unfold Track; decide)
  | abccb => exact read (model .abccb) 2 4 0 1 2 3 1 0 4 1 (by unfold Track; decide)
  | abbcc => exact read (model .abbcc) 2 4 3 0 2 4 3 0 2 1 (by unfold Track; decide)
  | bacea => exact read (model .bacea) 2 3 1 0 4 1 3 2 1 0 (by unfold Track; decide)
  | bacfa => exact read (model .bacfa) 2 3 1 2 3 1 4 3 2 1 (by unfold Track; decide)
  | bcdfe => exact read (model .bcdfe) 2 0 4 2 0 4 2 3 4 2 (by unfold Track; decide)
  | bcdef => exact read (model .bcdef) 2 0 4 1 0 3 4 0 3 1 (by unfold Track; decide)

end Butson.DirectionLaw.Optimizer
