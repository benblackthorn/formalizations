module

public import Order25OrbitLiftForms

public section

/- Use the explicit equivalences already defined on the five centred
   kernels, not their cardinalities. Every step stays in the same class. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Symmetric

/-- The ordinary class of the grid contains a symmetric representative of the two-sided form. -/
@[expose]
def Admits (x : Grid) : Prop := ∃ b, Represents (tag (array x)) b

theorem retain {x y : Grid} (h : cl y=cl x) (p : Admits y) : Admits x := by
  unfold Admits
  rw [← (grid_tag y x).mpr h]
  exact p

theorem centred (t z : Five) (ht : t≠0) (x : Grid)
    (h : x=J t (offset t z) x) : Admits x := by
  by_cases t1 : t=1
  · subst t
    by_cases z0 : z=0
    · rw [show offset 1 z=0 by simp [offset,z0]] at h
      obtain ⟨v,e⟩ := identityFree.surjective ⟨x,h⟩
      have hv : identityGrid v=x := (identityFree_val v).symm.trans (congrArg Subtype.val e)
      rw [← hv]
      exact ⟨_,identity_form v⟩
    · rw [show offset 1 z=1 by simp [offset,z0]] at h
      obtain ⟨v,e⟩ := translationFree.surjective ⟨x,h⟩
      have hv : translationGrid v=x := (translationFree_val v).symm.trans (congrArg Subtype.val e)
      rw [← hv]
      exact ⟨_,translate_form v⟩
  · rw [show offset t z=0 by simp [offset,t1]] at h
    rcases (show ∀ a : Five, a≠0 → a≠1 → a=4 ∨ a=2 ∨ a=3 by decide) t ht t1 with t4 | t23
    · subst t
      obtain ⟨v,e⟩ := reflectionFree.surjective ⟨x,h⟩
      have hv : reflectionGrid v=x := (reflectionFree_val v).symm.trans (congrArg Subtype.val e)
      rw [← hv]
      exact ⟨_,reflection_form v⟩
    · obtain ⟨v,e⟩ := (fourthFree t t23).surjective ⟨x,h⟩
      have hv : fourthGrid v=x := (fourthFree_val t t23 v).symm.trans (congrArg Subtype.val e)
      rw [← hv]
      exact ⟨_,fourth_form v⟩

theorem reduce_J (t z : Five) (ht : t≠0) (x : Grid) (h : x=J t z x) : Admits x := by
  let p := scale t z
  let y := centre t z
  let a : Aff := (⟨p,(align t z).1⟩,y)
  let c := right p y (left p y x)
  have hc : c=J t (offset t z) c :=
    (congrArg (fun b => right p y (left p y b)) h).trans
      (normalize_both p y t z (offset t z) (align t z).2 x)
  have stay : cl c=cl x := by
    change cl (right p y (left p y x))=cl x
    rw [commute]
    exact within (a,a) x
  exact retain stay (centred t z ht c hc)

theorem reduce_crossed (x : Grid) (h : cl (tr x)=cl x) : Admits x := by
  obtain ⟨⟨⟨⟨p,hp⟩,y⟩,⟨⟨r,hr⟩,z⟩⟩,e⟩ := same.mp h
  change crossed p y r z x=x at e
  have nc := normalize_pair p y r z x
  rw [e] at nc
  have ht := (show ∀ a b : Five, a≠0 → b≠0 → a*b≠0 by decide) r p hr hp
  exact retain (right_class p y hp x)
    (reduce_J (r*p) (r*y+z) ht (right p y x) nc)

end Symmetric
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
