module

public import Order25RowCounts

/-! Count direction assignments for row negation by one binary choice per fibre. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Reversal
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The involution that sends each row label to its additive inverse. -/
@[expose]
def negRow : Equiv.Perm F where
  toFun s := -s
  invFun s := -s
  left_inv := neg_neg
  right_inv := neg_neg

/-- Negate the argument of a direction and normalize the resulting permutation. -/
@[expose]
def image (l : Line) : Line := normal (negRow.trans l.val)
/-- The normalized permutation sends every pair of opposites to a pair of opposites. -/
@[expose]
def oddRay (l : Line) : Prop := ∀ s : F, l.val (-s) = -l.val s

/-- Stability means equality of the normalized direction, not of the raw permutation. -/
theorem invariant_iff (l : Line) : image l = l ↔ oddRay l := by
  constructor
  · intro h
    have h' : normal (negRow.trans l.val) = normal l.val := h.trans (normal_line l).symm
    obtain ⟨a,ha,_⟩ := (line_iff _ _).mp h'
    have entry (s : F) : l.val (-s) = a.1.val * l.val s + a.2 :=
      congrArg (fun p : Equiv.Perm F => p s) ha.symm
    have hb := entry 0
    rw [neg_zero,l.property.1,mul_zero,zero_add] at hb
    have step (s : F) : l.val (-s) = a.1.val * l.val s :=
      (entry s).trans (by rw [← hb,add_zero])
    have slope : l.val (-1) = a.1.val := by rw [step,l.property.2,mul_one]
    have ne : a.1.val ≠ 1 := by
      intro e
      exact (by decide : (-1:F) ≠ 1)
        (l.val.injective (slope.trans (e.trans l.property.2.symm)))
    have inv : a.1.val * a.1.val = 1 := by
      calc
        _ = a.1.val * l.val (-1) := by rw [slope]
        _ = l.val (-(-1)) := (step (-1)).symm
        _ = _ := by rw [neg_neg,l.property.2]
    have sign := (by decide : ∀ x : F, x*x=1 → x≠1 → x= -1) _ inv ne
    intro s
    rw [step s,sign,neg_one_mul]
  · intro h
    let a : Aff := (⟨-1,by decide⟩,0)
    have eq : negRow.trans l.val = act a l.val := by
      apply Equiv.ext
      intro s
      change l.val (-s) = (-1:F) * l.val s + 0
      rw [h s,neg_one_mul,add_zero]
    unfold image
    rw [eq,normal_act,normal_line]

/-- Interchange two and three, fixing zero, one and four. -/
@[expose]
def flip23 (s : F) : F := if s=2 then 3 else if s=3 then 2 else s

/-- The direction represented by the identity permutation. -/
@[expose]
def plain : Line := ⟨Equiv.refl F,rfl,rfl⟩
/-- The odd normalized direction that interchanges two and three. -/
@[expose]
def other : Line :=
  ⟨⟨flip23,flip23,(by decide : ∀ s : F, flip23 (flip23 s) = s),
     (by decide : ∀ s : F, flip23 (flip23 s) = s)⟩,by decide,by decide⟩

/-- Choose the transposition of two and three for true and the identity for false. -/
@[expose]
def choice (b : Bool) : Line := if b then other else plain
/-- Distinguish the two odd directions by testing whether two maps to three. -/
def bit (l : Line) : Bool := if l.val 2 = 3 then true else false

theorem odd_choice (b : Bool) : oddRay (choice b) := by
  cases b
  · intro s; rfl
  · change ∀ s : F, flip23 (-s) = -flip23 s
    decide

theorem bit_choice (b : Bool) : bit (choice b) = b := by
  cases b <;> decide

private theorem complement : ∀ a : F, a ≠ 0 → a ≠ 1 → a ≠ -1 → a=2 ∨ a=3 := by
  decide

theorem determine (l : Line) (h : oddRay l) : choice (bit l) = l := by
  have hm : l.val (-1) = -1 := (h 1).trans (congrArg Neg.neg l.property.2)
  have value : (choice (bit l)).val 2 = l.val 2 := by
    have h₂ (j : F) (hj : l.val j = j) (n : (2:F) ≠ j) : l.val 2 ≠ j :=
      fun e => n (l.val.injective (e.trans hj.symm))
    rcases complement (l.val 2) (h₂ 0 l.property.1 (by decide))
        (h₂ 1 l.property.2 (by decide)) (h₂ (-1) hm (by decide)) with t|t
    · unfold bit
      rw [t]; decide
    · unfold bit
      rw [t]; decide
  have a := odd_choice (bit l)
  have x : ∀ s : F, s=0 ∨ s=1 ∨ s= -1 ∨ s=2 ∨ s= -2 := by decide
  apply Subtype.ext
  apply Equiv.ext
  intro s
  rcases x s with e|e|e|e|e
  · rw [e,(choice (bit l)).property.1,l.property.1]
  · rw [e,(choice (bit l)).property.2,l.property.2]
  · rw [e,a 1,(choice (bit l)).property.2,hm]
  · rw [e,value]
  · rw [e,a 2,h 2,value]

open scoped Classical
/-- Assignments fixed after negating the row argument and renormalizing each direction. -/
abbrev Layout := {L : Labels // ∀ k, image (L k) = L k}

/-- One bit per fibre selects the odd directions of an assignment fixed by negation. -/
def layout : (F → Bool) ≃ Layout where
  toFun b := ⟨fun k => choice (b k), fun k => (invariant_iff _).mpr (odd_choice (b k))⟩
  invFun L k := bit (L.val k)
  left_inv b := funext fun k => bit_choice (b k)
  right_inv L := Subtype.ext (funext fun k =>
    determine (L.val k) ((invariant_iff _).mp (L.property k)))

theorem number : Fintype.card Layout = 32 := by
  have e := (Fintype.card_congr layout).symm
  rw [Fintype.card_fun,ZMod.card,show Fintype.card Bool = 2 by decide] at e
  exact e

end Order25.RowIncidence.Geometry.Reversal
