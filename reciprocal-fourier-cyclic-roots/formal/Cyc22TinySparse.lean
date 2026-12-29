module

import Cyc22FixtureMomentInvert
public import Cyc22TinyCofactors

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming point → atom

noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical

/-- S lists the possible nonzero keys, not necessarily the exact support.
    O may contain additional observations not used by the chosen minor. -/
inductive Picks (S O : F → Prop) : Prop where
  | none (empty : ∀ t, ¬ S t)
  | single (x a : F) (keys : ∀ t, S t ↔ t = x) (oa : O a)
  | pair (x y a b : F) (xy : x ≠ y) (ab : a ≠ b)
      (keys : ∀ t, S t ↔ t = x ∨ t = y) (oa : O a) (ob : O b)
  | triple (x y z a b c : F)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (keys : ∀ t, S t ↔ t = x ∨ t = y ∨ t = z) (oa : O a) (ob : O b) (oc : O c)

variable {K : Type} [Field K]

/-- Eleven-term character transform at a selected frequency. -/
@[expose] def transform (z : K) (f : F → K) (a : F) : K := ∑ t : F, entry z a t * f t

/-- Support containment in the given residue predicate. -/
@[expose] def Inside (S : F → Prop) (f : F → K) : Prop := ∀ t, ¬ S t → f t = 0

private theorem transform_atom (z : K) (x : F) (v : K) (a : F) :
    transform z (atom x v) a = entry z a x * v := by
  simp [transform,atom,mul_ite]

private theorem transform_add (z : K) (f g : F → K) (a : F) :
    transform z (f + g) a = transform z f a + transform z g a := by
  simp only [transform,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem transform_zero (z : K) (a : F) : transform z 0 a = 0 := by
  simp [transform]

namespace Place
variable (P : Place K)

/-- The original observation labels are sent to either a or −a in the two applications. -/
theorem sparse {S O : F → Prop} (pick : Picks S O)
    (σ : F → F) (inj : Function.Injective σ) (f : F → K)
    (supp : Inside S f) (van : ∀ a, O a → transform P.z f (σ a) = 0) :
    f = 0 := by
  cases pick with
  | none empty =>
    funext t
    exact supp t (empty t)
  | single x a keys oa =>
    have e : f = atom x (f x) := by
      funext t
      by_cases tx : t = x
      · subst t
        simp [atom]
      · simp [atom,tx,supp t (fun h => tx ((keys t).mp h))]
    have ha := van a oa
    rw [e,transform_atom] at ha
    have hx := (mul_eq_zero.mp ha).resolve_left (P.single (σ a) x)
    rw [e]
    funext t
    simp [atom,hx]
  | pair x y a b xy ab keys oa ob =>
    have e : f = atom x (f x) + atom y (f y) := by
      funext t
      by_cases tx : t = x
      · subst t
        simp [atom,xy]
      by_cases ty : t = y
      · subst t
        simp [atom,Ne.symm xy]
      have off : ¬ S t := by simp [keys,tx,ty]
      simp [atom,tx,ty,supp t off]
    have ha := van a oa
    have hb := van b ob
    rw [e,transform_add,transform_atom,transform_atom] at ha hb
    obtain ⟨hx,hy⟩ := P.two_zero (σ a) (σ b) x y (f x) (f y)
      (fun h => ab (inj h)) xy ha hb
    rw [e]
    funext t
    simp [atom,hx,hy]
  | triple x y z a b c xy xz yz ab ac bc keys oa ob oc =>
    have e : f = atom x (f x) + atom y (f y) + atom z (f z) := by
      funext t
      by_cases tx : t = x
      · subst t
        simp [atom,xy,xz]
      by_cases ty : t = y
      · subst t
        simp [atom,Ne.symm xy,yz]
      by_cases tz : t = z
      · subst t
        simp [atom,Ne.symm xz,Ne.symm yz]
      have off : ¬ S t := by simp [keys,tx,ty,tz]
      simp [atom,tx,ty,tz,supp t off]
    have ha := van a oa
    have hb := van b ob
    have hc := van c oc
    rw [e,transform_add,transform_add,transform_atom,transform_atom,transform_atom] at ha hb hc
    obtain ⟨hx,hy,hz⟩ := P.three_zero (σ a) (σ b) (σ c) x y z (f x) (f y) (f z)
      (fun h => ab (inj h)) (fun h => ac (inj h)) (fun h => bc (inj h)) xy xz yz ha hb hc
    rw [e]
    funext t
    simp [atom,hx,hy,hz]

end Place
end Cyc22Tiny11
end
