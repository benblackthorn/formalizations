module

public import Cyc22EraseLiveThreeTile

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Equality of the two reflected supports gives a direct or crossed
   matching of the two signed differences. This includes canceled middles. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical

theorem same_twins {a b : Axis} (e : ∀ x, twin a x % 2 = twin b x % 2) :
    associate a b := by
  by_cases n : a = 0
  · by_cases m : b = 0
    · exact Or.inl (n.trans m.symm)
    have p := (twins b b).mpr ⟨m,Or.inl rfl⟩
    have h := ((twins a b).mp ((e b).trans p)).2
    rcases h with f|f
    · exact Or.inl f.symm
    exact Or.inr (by rw [f,neg_neg])
  have p := (twins a a).mpr ⟨n,Or.inl rfl⟩
  exact ((twins b a).mp ((e a).symm.trans p)).2

theorem partner {a b c d : Axis} (n : a ≠ 0) (ne : ¬ associate a b)
    (e : ∀ x, (twin a x - twin b x)%2 = (twin c x - twin d x)%2) :
    associate a c ∨ associate a d := by
  by_cases f : associate a c
  · exact Or.inl f
  by_cases g : associate a d
  · exact Or.inr g
  have p := (twins a a).mpr ⟨n,Or.inl rfl⟩
  have q := unlit ne
  have r := unlit f
  have s := unlit g
  have h := e a
  rw [bitEq, Int.cast_sub, Int.cast_sub, (bitOne _).mp p,
    (bitZero _).mp q, (bitZero _).mp r, (bitZero _).mp s] at h
  exact ((by decide : (1:ZMod 2) - 0 ≠ 0 - 0) h).elim

theorem mate_pairs {a b c d : Axis} (ne : ¬ associate a b)
    (e : ∀ x, (twin a x - twin b x)%2 = (twin c x - twin d x)%2) :
    (associate a c ∧ associate b d) ∨ (associate a d ∧ associate b c) := by
  have cancel : ∀ i j : Axis, associate i j → ∀ x, twin i x = twin j x := by
    intro i j h x
    rcases h with e|e
    · rw [e]
    rw [e,twin,twin,neg_neg,add_comm]
  have bits : ∀ i j k l : ZMod 2, i - j = k - l →
      j - i = k - l ∧ (j = k → i = l) ∧ (j = l → i = k) ∧
      (i = k → j = l) ∧ (i = l → j = k) := by decide
  have row (x : Axis) :
      (twin a x : ZMod 2) - (twin b x : ZMod 2) =
        (twin c x : ZMod 2) - (twin d x : ZMod 2) := by
    simpa only [Int.cast_sub] using (bitEq _ _).mp (e x)
  by_cases n : a = 0
  · have k : b ≠ 0 := fun z => ne (Or.inl (n.trans z.symm))
    have rev : ∀ x, (twin b x - twin a x)%2 = (twin c x - twin d x)%2 := by
      intro x
      rw [bitEq, Int.cast_sub, Int.cast_sub]
      exact (bits _ _ _ _ (row x)).1
    rcases partner k (back ne) rev with h|h
    · right
      refine ⟨same_twins ?_,h⟩
      intro x
      have g := cancel _ _ h x
      exact (bitEq _ _).mpr ((bits _ _ _ _ (row x)).2.1
        (congrArg (fun t : ℤ => (t : ZMod 2)) g))
    left
    refine ⟨same_twins ?_,h⟩
    intro x
    have g := cancel _ _ h x
    exact (bitEq _ _).mpr ((bits _ _ _ _ (row x)).2.2.1
      (congrArg (fun t : ℤ => (t : ZMod 2)) g))
  rcases partner n ne e with h|h
  · left
    refine ⟨h,same_twins ?_⟩
    intro x
    have g := cancel _ _ h x
    exact (bitEq _ _).mpr ((bits _ _ _ _ (row x)).2.2.2.1
      (congrArg (fun t : ℤ => (t : ZMod 2)) g))
  right
  refine ⟨h,same_twins ?_⟩
  intro x
  have g := cancel _ _ h x
  exact (bitEq _ _).mpr ((bits _ _ _ _ (row x)).2.2.2.2
    (congrArg (fun t : ℤ => (t : ZMod 2)) g))

theorem sums {x y u v : Axis} (a : associate x u) (b : associate y v) :
    (associate (x+y) (u+v) ∧ associate (x-y) (u-v)) ∨
    (associate (x+y) (u-v) ∧ associate (x-y) (u+v)) := by
  rcases a with e|e <;> rcases b with f|f <;> rw [e,f]
  · exact Or.inl ⟨Or.inl rfl,Or.inl rfl⟩
  · exact Or.inr ⟨Or.inl (by ring),Or.inl (by ring)⟩
  · exact Or.inr ⟨Or.inr (by ring),Or.inr (by ring)⟩
  exact Or.inl ⟨Or.inr (by ring),Or.inr (by ring)⟩

theorem signs {x y u v : Axis} (a : associate (x+y) (u+v))
    (b : associate (x-y) (u-v)) :
    (associate x u ∧ associate y v) ∨ (associate x v ∧ associate y u) := by
  have h := sums a b
  have f : ∀ i j : Axis, associate (2*i) (2*j) ↔ associate i j := by
    unfold associate
    decide
  have g (i j : Axis) : i+j+(i-j)=2*i := by ring
  have k (i j : Axis) : i+j-(i-j)=2*j := by ring
  simp only [g,k,f] at h
  exact h

theorem origins {z t x y u v : Axis} (nx : x ≠ 0) (ny : y ≠ 0)
    (e : ∀ j, tile z x y j%2 = tile t u v j%2) :
    z = t ∧ ((associate x u ∧ associate y v) ∨ (associate x v ∧ associate y u)) := by
  have c := center_eq nx ny e
  subst t
  refine ⟨rfl,?_⟩
  have k (j : Axis) := e (j+z)
  simp only [tile,add_sub_cancel_right] at k
  rcases mate_pairs (ends nx ny) k with ⟨a,b⟩|⟨a,b⟩
  · exact signs a b
  have d : associate (x+y) (u+(-v)) := by rw [← sub_eq_add_neg]; exact a
  have g : associate (x-y) (u-(-v)) := by rw [sub_neg_eq_add]; exact b
  have f (i j : Axis) : associate i (-j) ↔ associate i j := by
    simp only [associate,neg_neg,or_comm]
  simpa only [f] using signs d g

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
