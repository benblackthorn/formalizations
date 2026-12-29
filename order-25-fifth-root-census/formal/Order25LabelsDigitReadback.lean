module

public import Order25LabelsDigitReader

public section

/- Two directed probes recover the index. The rest of the normalized
   square certifies it; no preliminary low-family hypothesis is needed. -/
namespace LegendrePairs.QuinticTranslation.DigitSix

theorem edges (n : Fin 6) (i : Point) : member n i o=0 ∧ member n o i=0 := by
  simp [member]

theorem choose_iff (p : F × F) (n : Fin 6) :
    choose p = some n ↔ p=(member n u v,member n v u) := by
  have positive : ∀ j : Fin 6, choose (member j u v,member j v u)=some j := by decide
  have inverse : ∀ t : F × F,
      (choose t).map (fun j => (member j u v,member j v u))=some t ∨
        choose t=none := by decide
  constructor
  · intro h
    have test := inverse p
    rw [h] at test
    rcases test with eq|bad
    · exact (Option.some.inj eq).symm
    · cases bad
  · rintro rfl
    exact positive n

private theorem finish_iff (A : Raw) (R S : Axis) (m : Option (Fin 6)) (n : Fin 6) :
    finish A R S m=some n ↔ m=some n ∧ rest A R S n := by
  cases m with
  | none => simp [finish]
  | some j =>
    by_cases h : rest A R S j
    · rw [finish,ite_eq_left h]
      constructor
      · intro e
        have eq := Option.some.inj e
        subst j
        exact ⟨rfl,h⟩
      · exact And.left
    · rw [finish,ite_eq_right h]
      constructor
      · intro bad; cases bad
      · rintro ⟨e,ok⟩
        have eq := Option.some.inj e
        subst j
        exact (h ok).elim

theorem scan_iff (A : Raw) (R S : Axis) (n : Fin 6) :
    scan A R S=some n ↔ legal A ∧ ∀ i j, corner A R S i j=member n i j := by
  by_cases h : legal A
  · rw [scan,ite_eq_left h,finish_iff,choose_iff]
    constructor
    · rintro ⟨pair,check⟩
      refine ⟨h,?_⟩
      intro i j
      by_cases hi : i=o
      · subst i; rw [(edges n j).2]; unfold corner; ring
      by_cases hj : j=o
      · subst j; rw [(edges n i).1]; unfold corner; ring
      by_cases first : (i,j)=(u,v)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
        exact congrArg Prod.fst pair
      by_cases second : (i,j)=(v,u)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj second
        exact congrArg Prod.snd pair
      exact check i j ⟨hi,hj,first,second⟩
    · rintro ⟨_,all⟩
      exact ⟨Prod.ext (all u v) (all v u),fun i j _ => all i j⟩
  · rw [scan,ite_eq_right h]
    exact iff_of_false (by intro bad; cases bad) (fun ok => h ok.1)

theorem original_digits (n : Fin 6) : digits (original n)=member n := by
  funext i j
  exact (show ∀ x : F, (x.val : F)=x by decide) (member n i j)

private theorem centred (A : Raw) (h : border A) (i j : Point) :
    corner A (Equiv.refl Point) (Equiv.refl Point) i j=digits A i j := by
  have first (k : Point) : A o k=0 := by
    by_cases t : k=o
    · subst k; exact h.1 o
    · exact h.2 k t
  change digits A i j - digits A i o - digits A o j + digits A o o = digits A i j
  simp [digits,h.1,first]

theorem literal_iff (A : Raw) (n : Fin 6) : literal A=some n ↔ A=original n := by
  constructor
  · intro ok
    by_cases h : border A
    · rw [literal,ite_eq_left h,scan_iff] at ok
      funext i j
      have e := (centred A h i j).symm.trans (ok.2 i j)
      have small : (digits A i j).val=A i j :=
        (show ∀ a : Fin 5, (a.val : F).val=a.val by decide) ⟨A i j,ok.1 i j⟩
      exact small.symm.trans (congrArg (fun t : F => t.val) e)
    · rw [literal,ite_eq_right h] at ok
      cases ok
  · rintro rfl
    have h : border (original n) := by
      constructor
      · intro i; rw [original,(edges n i).1]; rfl
      · intro j _; rw [original,(edges n j).2]; rfl
    rw [literal,ite_eq_left h,scan_iff]
    exact ⟨fun i j => (show ∀ x : F, x.val<5 by decide) (member n i j),
      fun i j => (centred _ h i j).trans (congrFun (congrFun (original_digits n) i) j)⟩

end LegendrePairs.QuinticTranslation.DigitSix
