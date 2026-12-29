/- Every contracted clique move below is expanded back into actual
   graph edges. No table of representatives is an input. -/
module

public import BHT11SwapAllBase

import Mathlib.Algebra.Field.ZMod

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section
attribute [local instance] fivePrime

/-- State on a line of slope `m` whose value at block four is `a`. -/
@[expose] def regular (p a m i : F) : State := ⟨a-m*(4-i), i, p, p*m⟩
/-- State at block four with the given intercept and scaled frequency. -/
@[expose] def apex (p a n : F) : State := ⟨a, 4, p, p*n⟩

/-- The exceptional permutation has a secant of the prescribed slope through the given point. -/
@[expose] def Spoke (a d : F) : Prop :=
  ∃ s : F, s ≠ a ∧ twist a - twist s = d * (a-s)

/-- Ratio of two nonzero secant slopes through the same point. -/
@[expose] def Ratio (a g : F) : Prop :=
  ∃ e : F, e ≠ 0 ∧ Spoke a e ∧ Spoke a (g*e)

theorem literal_step {p i j s t m n : F} (hp : p ≠ 0) (hj : j ≠ i)
    (hm : perm i t - perm i s = m * (j-i))
    (hn : perm j t - perm j s = n * (j-i)) :
    Walk 1 ⟨s,i,p,p*m⟩ ⟨t,j,p,p*n⟩ := by
  let u := p / (j-i)
  have hu : u ≠ 0 := div_ne_zero hp (sub_ne_zero.mpr hj)
  have eu : u * (j-i) = p := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
  have factor (z : F) : u * (z * (j-i)) = p*z := by
    rw [mul_left_comm, eu, mul_comm z]
  have v := Walk.step hu s i t j
  unfold left right at v
  rw [hm, hn, eu, factor, factor] at v
  exact v

theorem clique {p i j : F} (hp : p ≠ 0) (hi : i ≠ 4) (hj : j ≠ 4) (a m : F) :
    Walk 1 (regular p a m i) (regular p a m j) := by
  by_cases h : j = i
  · subst j
    exact .stay _ _
  unfold regular
  apply literal_step hp h
  · rw [ordinary hi, ordinary hi]
    ring
  · rw [ordinary hj, ordinary hj]
    ring

theorem realize {p m a d : F} (hp : p ≠ 0) (hm : m ≠ 0) (w : Spoke a d) :
    ∃ i : F, i ≠ 4 ∧ Walk 1 (regular p a m i) (apex p a (m*d)) := by
  obtain ⟨s,hs,he⟩ := w
  let i : F := 4 - (a-s)/m
  have e : m*(4-i) = a-s := by
    unfold i
    rw [sub_sub_cancel, mul_comm, div_mul_cancel₀ _ hm]
  have hi : i ≠ 4 := by
    intro h
    rw [h,sub_self,mul_zero] at e
    exact (sub_ne_zero.mpr hs.symm) e.symm
  refine ⟨i,hi,?_⟩
  unfold regular apex
  rw [e,sub_sub_cancel]
  apply literal_step hp hi.symm
  · rw [ordinary hi, ordinary hi]
    exact e.symm
  · change twist a - twist s = m*d*(4-i)
    rw [he, ← e]
    ring

theorem move {p n a g : F} (hp : p ≠ 0) (hn : n ≠ 0) (r : Ratio a g) :
    Walk 3 (apex p a n) (apex p a (n*g)) := by
  obtain ⟨e,he,we,wg⟩ := r
  have hm := div_ne_zero hn he
  obtain ⟨i,hi,li⟩ := realize hp hm we
  obtain ⟨j,hj,lj⟩ := realize hp hm wg
  have v := (li.symm.trans (clique hp hi hj a (n/e))).trans lj
  have eq : n/e * (g*e) = n*g := by
    rw [mul_left_comm, div_mul_cancel₀ _ he, mul_comm g]
  rw [eq,div_mul_cancel₀ _ he] at v
  exact v

theorem enter {p m a e i : F} (hp : p ≠ 0) (hm : m ≠ 0)
    (hi : i ≠ 4) (w : Spoke a e) :
    Walk 2 (regular p a m i) (apex p a (m*e)) := by
  obtain ⟨j,hj,v⟩ := realize hp hm w
  exact (clique hp hi hj a m).trans v

end
end Butson.ShiftChart.Swap.Graph.All
