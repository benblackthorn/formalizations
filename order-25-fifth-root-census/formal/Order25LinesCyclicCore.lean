module

public import Order25LinesCentral

/-! Determine the permutations commuting with doubling on the field of five elements. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (sizes)

/-- A nonzero element of the field of five labels. -/
abbrev Nonzero5 := {x : F // x ≠ 0}

theorem units_four : Fintype.card Nonzero5 = 4 := by
  have h := sizes.2.1
  change Fintype.card (Nonzero5 × F) = 20 at h
  rw [Fintype.card_prod,ZMod.card] at h
  apply mul_right_cancel₀ (by decide : (5 : ℕ) ≠ 0)
  exact h

theorem core_advance : Fintype.card (Core advance) = 5 := by
  have bij : Function.Bijective (fun p : Core advance => p.val 0) := by
    constructor
    · intro p q h
      have step (x : F) (e : p.val x = q.val x) :
          p.val (x+1) = q.val (x+1) := by
        exact (p.property x).trans ((congrArg advance e).trans (q.property x).symm)
      have h0 : p.val 0 = q.val 0 := h
      have h1 := step 0 h0
      have h2 := step 1 h1
      have h3 := step 2 h2
      have h4 := step 3 h3
      apply Subtype.ext
      apply Equiv.ext
      intro s
      rcases labels5 s with rfl|rfl|rfl|rfl|rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · intro a
      refine ⟨⟨turn 1 a one_ne_zero,?_⟩,?_⟩
      · intro s
        change 1*(s+1)+a = (1*s+a)+1
        ring
      · change 1*0+a=a
        ring
  exact (Fintype.card_congr (Equiv.ofBijective _ bij)).trans (ZMod.card 5)

theorem twice_zero (p : Core twice) : p.val 0 = 0 := by
  have h : p.val (2*0) = 2*p.val 0 := p.property 0
  rw [mul_zero] at h
  exact (by decide : ∀ x : F, x = 2*x → x = 0) _ h

/-- A permutation commuting with doubling is determined by its nonzero value at one. -/
def twiceMark (p : Core twice) : Nonzero5 :=
  ⟨p.val 1,fun h => one_ne_zero (p.val.injective (h.trans (twice_zero p).symm))⟩

theorem core_twice : Fintype.card (Core twice) = 4 := by
  have bij : Function.Bijective twiceMark := by
    constructor
    · intro p q h
      have step (x : F) (e : p.val x = q.val x) :
          p.val (2*x) = q.val (2*x) :=
        (p.property x).trans ((congrArg twice e).trans (q.property x).symm)
      have h1 : p.val 1 = q.val 1 := congrArg Subtype.val h
      have h2 := step 1 h1
      have h4 := step 2 h2
      have h3 := step 4 h4
      apply Subtype.ext
      apply Equiv.ext
      intro s
      rcases labels5 s with rfl|rfl|rfl|rfl|rfl
      · exact (twice_zero p).trans (twice_zero q).symm
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · intro a
      refine ⟨⟨turn a.val 0 a.property,?_⟩,?_⟩
      · intro s
        change a.val*(2*s)+0 = 2*(a.val*s+0)
        ring
      · apply Subtype.ext
        change a.val*1+0 = a.val
        ring
  exact (Fintype.card_congr (Equiv.ofBijective _ bij)).trans units_four

end LegendrePairs.Order25.Lines.Orbit
