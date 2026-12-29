module

public import Cyc22EraseLiveThreeResidues

public section

/- The integral relation annihilating a pair of columns can be made
   nonzero on the constant column if the opposite line sees that column.
   The argument does not require rank two. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical

/-- Three-term complex linear combination with cast coefficients. -/
@[expose] def tr (a b c : ℤ) (x y z : ℂ) := (a:ℂ)*x + (b:ℂ)*y + (c:ℂ)*z

theorem wedge {a b c d e f : ℤ} {x y z : ℂ}
    (h : tr a b c x y z = 0) (k : tr d e f x y z = 0)
    (n : x+y+z ≠ 0) (deg : b*f-c*e + (c*d-a*f) + (a*e-b*d) = 0) :
    b*f-c*e = 0 := by
  have q : ((b:ℂ)*f-(c:ℂ)*e + ((c:ℂ)*d-(a:ℂ)*f) + ((a:ℂ)*e-(b:ℂ)*d)) = 0 := by exact_mod_cast deg
  have u : (x+y+z)*((b:ℂ)*f-(c:ℂ)*e) = 0 := by
    calc
      _ = x*((b:ℂ)*f-(c:ℂ)*e + ((c:ℂ)*d-(a:ℂ)*f) + ((a:ℂ)*e-(b:ℂ)*d)) +
        ((f:ℂ)-e)*tr a b c x y z + ((b:ℂ)-c)*tr d e f x y z := by unfold tr; ring
      _ = 0 := by rw [q,h,k]; ring
  have v := (mul_eq_zero.mp u).resolve_left n
  exact_mod_cast v

theorem relation {a b c d e f : ℤ} {x y z : ℂ}
    (h : tr a b c x y z = 0) (k : tr d e f x y z = 0) :
    ∃ u v w : ℤ, u*a+v*b+w*c=0 ∧ u*d+v*e+w*f=0 ∧
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ (x+y+z ≠ 0 → u+v+w ≠ 0) := by
  have some_nonzero (i j l : ℤ) (nz : i+j+l ≠ 0) : i ≠ 0 ∨ j ≠ 0 ∨ l ≠ 0 := by
    by_cases ha : i = 0
    · by_cases hb : j = 0
      · exact Or.inr (Or.inr (fun hc => nz (by rw [ha,hb,hc,zero_add,zero_add])))
      exact Or.inr (Or.inl hb)
    exact Or.inl ha
  let p := b*f-c*e
  let q := c*d-a*f
  let r := a*e-b*d
  by_cases cr : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0
  · refine ⟨p,q,r,by unfold p q r; ring,by unfold p q r; ring,cr,?_⟩
    intro nz line
    rcases cr with u|v|w
    · exact u (wedge h k nz line)
    · apply v
      exact wedge (a:=b) (b:=c) (c:=a) (d:=e) (e:=f) (f:=d)
        (x:=y) (y:=z) (z:=x)
        (by unfold tr; rw [add_comm,← add_assoc]; exact h)
        (by unfold tr; rw [add_comm,← add_assoc]; exact k)
        (by intro j; apply nz; rw [add_assoc,add_comm]; exact j)
        (by change q+r+p = 0; rw [add_comm,← add_assoc]; exact line)
    · apply w
      exact wedge (a:=c) (b:=a) (c:=b) (d:=f) (e:=d) (f:=e)
        (x:=z) (y:=x) (z:=y)
        (by unfold tr; rw [add_assoc,add_comm]; exact h)
        (by unfold tr; rw [add_assoc,add_comm]; exact k)
        (by intro j; apply nz; rw [add_comm,← add_assoc]; exact j)
        (by change r+p+q = 0; rw [add_assoc,add_comm]; exact line)
  have q0 : c*d-a*f=0 := by by_contra z'; exact cr (.inr (.inl z'))
  have r0 : a*e-b*d=0 := by by_contra z'; exact cr (.inr (.inr z'))
  by_cases ab : a=b
  · by_cases ac : a=c
    · by_cases de : d=e
      · by_cases df : d=f
        · by_cases tot : x+y+z=0
          · exact ⟨1,-1,0,by simp [ab],by simp [de],.inl (by decide),fun g => (g tot).elim⟩
          have same (i j l : ℤ) (ij : i=j) (il : i=l) (bnd : tr i j l x y z=0) : i=0 := by
            unfold tr at bnd
            rw [← ij,← il,← mul_add,← mul_add] at bnd
            have o := (mul_eq_zero.mp bnd).resolve_right tot
            exact_mod_cast o
          have a0 := same a b c ab ac h
          have d0 := same d e f de df k
          exact ⟨1,0,0,by simp [a0],by simp [d0],.inl (by decide),fun _ => by decide⟩
        have nz : f+0+(-d) ≠ 0 := by
          simpa only [add_zero, sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm df)
        refine ⟨f,0,-d,?_,by ring,some_nonzero _ _ _ nz,fun _ => nz⟩
        calc
          _ = -(c*d-a*f) := by ring
          _ = 0 := by rw [q0,neg_zero]
      have nz : e+(-d)+0 ≠ 0 := by
        simpa only [add_zero, sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm de)
      refine ⟨e,-d,0,?_,by ring,some_nonzero _ _ _ nz,fun _ => nz⟩
      calc
        _ = a*e-b*d := by ring
        _ = 0 := r0
    have nz : c+0+(-a) ≠ 0 := by
      simpa only [add_zero, sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm ac)
    refine ⟨c,0,-a,by ring,?_,some_nonzero _ _ _ nz,fun _ => nz⟩
    calc
      _ = c*d-a*f := by ring
      _ = 0 := q0
  have nz : b+(-a)+0 ≠ 0 := by
    simpa only [add_zero, sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm ab)
  refine ⟨b,-a,0,by ring,?_,some_nonzero _ _ _ nz,fun _ => nz⟩
  calc
    _ = -(a*e-b*d) := by ring
    _ = 0 := by rw [r0,neg_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
