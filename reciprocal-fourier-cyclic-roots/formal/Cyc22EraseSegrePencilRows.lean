module

public import Cyc22EraseSegrePatchUnit

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {s : R} {X Y T : G → R}

/-- Anchored plane with reference coordinate at the origin. -/
abbrev pivotZero : Plane := coordinate (0,0)

/-- X,Y,T are the original time, time-inverse and frequency-inverse
    slots, respectively. The actual weighted dual vector is -T. -/
structure PencilRows (q : ℂ) (s : R) (X Y T : G → R) : Prop where
  gauge : X 0 = 1
  time : ∀ i, X i * Y i = 1
  freq : ∀ j, fwd q X j * T j = 1
  diff : ∀ i : Off, (1+s) * Y i.val = dual q T i.val

/-- Reciprocal time coordinates multiplied by the varying row charges. -/
@[expose] def twist (s : R) (Y : G → R) (i : G) := (1+s * algebraMap ℂ R (pivotZero.μ i)) * Y i

theorem twisted_off (s : R) (Y : G → R) (i : G) (h : i ≠ 0) :
    twist s Y i = (1+s)*Y i := by
  have mu : pivotZero.μ i = 1 := by
    change (1:ℂ) - (if i = 0 then 22 else 0) = 1
    rw [ite_eq_right h,sub_zero]
  rw [twist,mu,map_one,mul_one]

theorem PencilRows.twisted (r : PencilRows q s X Y T) (i : G) :
    X i * twist s Y i = 1+s * algebraMap ℂ R (pivotZero.μ i) := by
  rw [twist,mul_left_comm,r.time,mul_one]

theorem PencilRows.every (r : PencilRows q s X Y T) (i : G) :
    twist s Y i = dual q T i := by
  have off (l : G) (hl : l ≠ 0) : twist s Y l = dual q T l :=
    (twisted_off s Y l hl).trans (r.diff ⟨l,hl⟩)
  by_cases hi : i = 0
  · subst i
    have pair : (∑ l, X l * dual q T l) = ∑ j, fwd q X j * T j := by
      simp only [dual,fwd,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    have zero : (∑ i, pivotZero.μ i) = 0 := by
      have h := pivotZero.balanced
      have v : (∑ i, pivotZero.ν i) = 0 := Finset.sum_eq_zero fun _ _ => rfl
      rw [v,add_zero] at h
      exact h
    have total : (∑ l, X l * (twist s Y l - dual q T l)) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,pair,r.twisted,r.freq]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,zero,map_zero,
        mul_zero,add_zero,sub_self]
    rw [Finset.sum_eq_single (0 : G)] at total
    · rw [r.gauge,one_mul] at total
      exact sub_eq_zero.mp total
    · intro l _ hl
      rw [off l hl,sub_self,mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · exact off i hi

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
