module

public import Cyc22EraseLiveThreeMass

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Two binary four-term tiles can agree only at the same reflection center.
   Prove that fact on the actual order-eleven additive group, allowing
   coincident central atoms to cancel. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (dot)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Equality up to negation of two residues. -/
@[expose] def associate (a b : Axis) : Prop := a = b ∨ a = -b
/-- Sum of the point masses at a residue and its negative. -/
@[expose] def twin (a x : Axis) : ℤ := dot a x + dot (-a) x
/-- Translated difference of two symmetric pairs of masses. -/
@[expose] def tile (z u v x : Axis) : ℤ := twin (u+v) (x-z) - twin (u-v) (x-z)

theorem twins : ∀ a x : Axis, twin a x % 2 = 1 ↔ x ≠ 0 ∧ (x = a ∨ x = -a) :=
  by decide

theorem unlit {a x : Axis} (ne : ¬ associate x a) : twin a x % 2 = 0 := by
  have k : twin a x % 2 ≠ 1 := fun e => ne ((twins a x).mp e).2
  have test : ∀ i j : Axis, twin i j % 2 ≠ 1 → twin i j % 2 = 0 := by decide
  exact test _ _ k

theorem ends {u v : Axis} (u0 : u ≠ 0) (v0 : v ≠ 0) :
    ¬ associate (u+v) (u-v) := by
  have f : ∀ x y : Axis, x ≠ 0 → y ≠ 0 →
      ¬ (x+y = x-y ∨ x+y = -(x-y)) := by decide
  exact f u v u0 v0

theorem back {x y : Axis} (ne : ¬ associate x y) : ¬ associate y x := by
  rintro (e|e)
  · exact ne (Or.inl e.symm)
  · exact ne (Or.inr (by rw [e,neg_neg]))

theorem at_center (z u v : Axis) : tile z u v z % 2 = 0 := by
  have f : ∀ a : Axis, twin a 0 % 2 = 0 := by decide
  rw [tile,sub_self]
  have a := f (u+v)
  have b := f (u-v)
  rw [bitZero, Int.cast_sub, (bitZero _).mp a, (bitZero _).mp b, sub_zero]

theorem lit {z u v : Axis} (a : u ≠ 0) (b : v ≠ 0) :
    ∃ j, tile z u v j % 2 = 1 := by
  have d := ends a b
  by_cases n : u+v = 0
  · have t : u-v ≠ 0 := fun e => d (Or.inl (n.trans e.symm))
    have one := (twins (u-v) (u-v)).mpr ⟨t,Or.inl rfl⟩
    have zero := unlit (back d)
    refine ⟨u-v+z,?_⟩
    rw [tile,add_sub_cancel_right]
    rw [bitOne, Int.cast_sub, (bitZero _).mp zero, (bitOne _).mp one]
    decide
  have one := (twins (u+v) (u+v)).mpr ⟨n,Or.inl rfl⟩
  have zero := unlit d
  refine ⟨u+v+z,?_⟩
  rw [tile,add_sub_cancel_right]
  rw [bitOne, Int.cast_sub, (bitOne _).mp one, (bitZero _).mp zero, sub_zero]

theorem reflect (z u v x : Axis) : tile z u v (2*z-x) = tile z u v x := by
  have h : ∀ a b : Axis, twin a (-b) = twin a b := by decide
  rw [tile,tile,show 2*z-x-z = -(x-z) by ring,h,h]

theorem center_eq {z u v t a b : Axis} (lu : u ≠ 0) (lv : v ≠ 0)
    (e : ∀ j, tile z u v j % 2 = tile t a b j % 2) : z = t := by
  by_contra ne
  let d := 2*(t-z)
  have nd : d ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr (Ne.symm ne))
  have step (x : Axis) : tile z u v (x+d) % 2 = tile z u v x % 2 := by
    rw [show x+d=2*t-(2*z-x) by unfold d; ring,e,reflect,← e,reflect]
  obtain ⟨i,hi⟩ := lit (z := z) lu lv
  have many (k : ℕ) : tile z u v (i + k*d) % 2 = 1 := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step]
      exact ih
  let c := (z-i)/d
  have cv : ∀ x : Axis, (x.val : Axis) = x := by decide
  have x := many c.val
  have land : i + c*d = z := by
    unfold c
    rw [div_mul_cancel₀ _ nd]
    ring
  rw [cv,land,at_center] at x
  exact (by decide : (0:ℤ) ≠ 1) x

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
