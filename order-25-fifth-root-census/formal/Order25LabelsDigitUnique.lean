module

public import Order25LabelsDigitBend
public import Order25OrbitMoveWord

public section

/- Successful placements of a given raw array have one and the same
   decoded index. The witnessing permutations need not be unique. -/
namespace LegendrePairs.QuinticTranslation.DigitSix.Placement

open LegendrePairs.QuinticTranslation.LabelGuard (Reads)
open LegendrePairs.QuinticTranslation.LabelGuard.TransposeJoin (Ordinary undo stay)
open Support

private theorem survives (l q x : F) (hl : l≠0) (hq : q≠0) :
    l^3*q^2*x=0 ↔ x=0 :=
  (show ∀ a b t : F, a≠0 → b≠0 → (a^3*b^2*t=0 ↔ t=0) by decide) l q x hl hq

private theorem label_test :
    ∀ i j : Fin 6,
      (beta j=0 ↔ beta i=0) → (gamma j=0 ↔ gamma i=0) →
      (beta i=0 → gamma i=0 → ∃ t : F, t≠0 ∧ alpha j=t^2*alpha i) → i=j := by
  decide

variable {R S : Axis} {f g : Point → F} {n m : Fin 6}

theorem from_curve (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (hn : n≠0) :
    n=m := by
  obtain ⟨l,q,c,d,hl,hq,ha,hb,he⟩ := signed h hn
  apply label_test
  · rw [hb]
    exact survives l q _ hl hq
  · rw [he]
    exact survives q l _ hq hl
  · intro b e
    refine ⟨l*q,(show ∀ x y : F, x≠0 → y≠0 → x*y≠0 by decide) l q hl hq,?_⟩
    rw [ha,b,e]
    ring

theorem from_move (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) : n=m := by
  by_cases hn : n=0
  · by_cases hm : m=0
    · exact hn.trans hm.symm
    · exact (from_curve (inverse_move h) hm).symm
  · exact from_curve h hn

variable {A B : Raw} {U V : Axis}

theorem across (p : scan A R S=some n) (q : scan B U V=some m) :
    Ordinary (digits A) (digits B) ↔ n=m := by
  obtain ⟨_,f₁,g₁,e₁⟩ := (fixed_axes A R S n).mp p
  obtain ⟨_,f₂,g₂,e₂⟩ := (fixed_axes B U V m).mp q
  have x : Ordinary (digits A) (member n) := ⟨⟨R,S,f₁,g₁⟩,e₁⟩
  have y : Ordinary (digits B) (member m) := ⟨⟨U,V,f₂,g₂⟩,e₂⟩
  constructor
  · intro link
    have h : Ordinary (member n) (member m) :=
      LabelGuard.TransposeJoin.append (undo x) (LabelGuard.TransposeJoin.append link y)
    obtain ⟨⟨r,t,a,b⟩,eq⟩ := h
    exact from_move eq
  · intro eq
    subst m
    exact LabelGuard.TransposeJoin.append x (undo y)

theorem unique_index (p : scan A R S=some n) (q : scan A U V=some m) : n=m :=
  (across p q).mp (stay (digits A))

theorem all_placements (p : scan A R S=some n) (j : Fin 6) :
    (∃ U V : Axis, scan A U V=some j) ↔ j=n := by
  constructor
  · rintro ⟨U,V,q⟩
    exact unique_index q p
  · rintro rfl
    exact ⟨R,S,p⟩

theorem opposite_placements (p : scan A R S=some n) (j : Fin 6) :
    (∃ U V : Axis, scan (opposite A) U V=some j) ↔ j=mirror n :=
  all_placements (swapped p) j

end LegendrePairs.QuinticTranslation.DigitSix.Placement
