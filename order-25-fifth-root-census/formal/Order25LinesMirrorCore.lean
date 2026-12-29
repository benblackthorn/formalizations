module

public import Order25LinesCyclicCore

/-! Compute the centralizer contribution for the reflection. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

theorem mirror_zero (p : Core mirror) : p.val 0 = 0 := by
  have h : p.val (-0) = -p.val 0 := p.property 0
  rw [neg_zero] at h
  exact (by decide : ∀ x : F, x = -x → x = 0) _ h

theorem mirror_marks {p q : Core mirror}
    (a : p.val 1 = q.val 1) (b : p.val 2 = q.val 2) : p = q := by
  have opp (x : F) (h : p.val x = q.val x) :
      p.val (-x) = q.val (-x) :=
    (p.property x).trans ((congrArg mirror h).trans (q.property x).symm)
  apply Subtype.ext
  apply Equiv.ext
  intro s
  rcases labels5 s with rfl|rfl|rfl|rfl|rfl
  · exact (mirror_zero p).trans (mirror_zero q).symm
  · exact a
  · exact b
  · exact opp 2 b
  · exact opp 1 a

/-- A nonzero scale times the identity or the cube gives a permutation commuting with negation. -/
noncomputable def signedPair (v : Nonzero5 × Bool) : Core mirror :=
  ⟨(if v.2 then cube else Equiv.refl F).trans (turn v.1.val 0 v.1.property),by
    intro s
    rcases v with ⟨a,b⟩
    cases b
    · change a.val*(-s)+0 = -(a.val*s+0)
      ring
    · change a.val*(-s)^3+0 = -(a.val*s^3+0)
      ring⟩

theorem signed_one (a : Nonzero5) (b : Bool) :
    (signedPair (a,b)).val 1 = a.val := by
  cases b
  · change a.val*1+0 = a.val
    ring
  · change a.val*1^3+0 = a.val
    ring

theorem signed_two (a : Nonzero5) (b : Bool) :
    (signedPair (a,b)).val 2 = if b then -(2*a.val) else 2*a.val := by
  cases b
  · change a.val*2+0 = 2*a.val
    ring
  · change a.val*2^3+0 = -(2*a.val)
    exact (by decide : ∀ x : F, x*2^3+0 = -(2*x)) _

theorem signed_bijective : Function.Bijective signedPair := by
  constructor
  · rintro ⟨a,b⟩ ⟨x,y⟩ h
    have ha := congrArg (fun p : Core mirror => p.val 1) h
    change (signedPair (a,b)).val 1 = (signedPair (x,y)).val 1 at ha
    rw [signed_one,signed_one] at ha
    have hx : a=x := Subtype.ext ha
    subst x
    have hb := congrArg (fun p : Core mirror => p.val 2) h
    change (signedPair (a,b)).val 2 = (signedPair (a,y)).val 2 at hb
    rw [signed_two,signed_two] at hb
    have hy := (by decide : ∀ (u : F) (i j : Bool), u ≠ 0 →
      (if i then -(2*u) else 2*u) = (if j then -(2*u) else 2*u) → i = j)
      a.val b y a.property hb
    rw [hy]
  · intro p
    let a : Nonzero5 := ⟨p.val 1,fun h =>
      one_ne_zero (p.val.injective (h.trans (mirror_zero p).symm))⟩
    have hn : p.val 2 ≠ 0 := fun h => (by decide : (2 : F) ≠ 0)
      (p.val.injective (h.trans (mirror_zero p).symm))
    have he : p.val 2 ≠ a.val := fun h => (by decide : (2 : F) ≠ 1)
      (p.val.injective (show p.val 2 = p.val 1 from h))
    have hm : p.val 2 ≠ -a.val := fun h => (by decide : (2 : F) ≠ -1)
      (p.val.injective (h.trans (p.property 1).symm))
    obtain ⟨b,hb⟩ := (by decide :
      ∀ x y : F, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x →
        ∃ i : Bool, (if i then -(2*x) else 2*x) = y)
      a.val (p.val 2) a.property hn he hm
    exact ⟨(a,b),mirror_marks (signed_one a b) ((signed_two a b).trans hb)⟩

theorem core_mirror : Fintype.card (Core mirror) = 8 := by
  have h : Fintype.card Bool = 2 := by decide
  rw [← Fintype.card_congr (Equiv.ofBijective _ signed_bijective),
    Fintype.card_prod,units_four,h]

end LegendrePairs.Order25.Lines.Orbit
