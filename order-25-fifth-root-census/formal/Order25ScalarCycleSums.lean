module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Quot

/-! Characterize the range of a scalar difference operator by vanishing sums on cycles. -/

public section
noncomputable section
namespace Order25.ScalarCycleSums

open scoped BigOperators Classical

universe u v
variable {I : Type u} {K : Type v} [Fintype I] [CommRing K]

/-- One index per actual cycle, including a singleton for every fixed point. -/
abbrev Cycle (p : Equiv.Perm I) := Quotient (Equiv.Perm.SameCycle.setoid p)

/-- The cycle containing i under the permutation p, including a singleton if p fixes i. -/
@[expose] def cycleLabel (p : Equiv.Perm I) (i : I) : Cycle p :=
  Quotient.mk _ i

omit [Fintype I] in
theorem cycleLabel_eq_iff (p : Equiv.Perm I) (i j : I) :
    cycleLabel p i = cycleLabel p j ↔ p.SameCycle i j :=
  ⟨Quotient.exact,Quotient.sound (s := Equiv.Perm.SameCycle.setoid p) (a := i) (b := j)⟩

omit [Fintype I] in
private theorem cycleLabel_step (p : Equiv.Perm I) (i : I) :
    cycleLabel p (p i) = cycleLabel p i :=
  ((cycleLabel_eq_iff p i (p i)).mpr ⟨1,by simp⟩).symm

omit [Fintype I] in
private theorem cycleLabel_out (p : Equiv.Perm I) (c : Cycle p) :
    cycleLabel p c.out = c :=
  Quotient.out_eq c

/-- Sum each distinct original coordinate only once. -/
@[expose]
def scalarCycleSum (p : Equiv.Perm I) : (I → K) →ₗ[K] (Cycle p → K) where
  toFun X c := ∑ i : I, if cycleLabel p i = c then X i else 0
  map_add' X Y := by
    funext c
    change (∑ i : I, if cycleLabel p i = c then X i + Y i else 0) =
      (∑ i : I, if cycleLabel p i = c then X i else 0) +
      ∑ i : I, if cycleLabel p i = c then Y i else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : cycleLabel p i = c <;> simp [h]
  map_smul' a X := by
    funext c
    change (∑ i : I, if cycleLabel p i = c then a * X i else 0) =
      a * ∑ i : I, if cycleLabel p i = c then X i else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : cycleLabel p i = c <;> simp [h]

theorem scalarCycleSum_apply (p : Equiv.Perm I) (X : I → K) (c : Cycle p) :
    scalarCycleSum p X c = ∑ i : I, if cycleLabel p i = c then X i else 0 :=
  rfl

/-- The exact singleton clause, not a support-of-cycle predicate. -/
theorem scalarCycleSum_at_fixed (p : Equiv.Perm I) (i : I) (hi : p i = i)
    (X : I → K) : scalarCycleSum p X (cycleLabel p i) = X i := by
  have h (j : I) : cycleLabel p j = cycleLabel p i ↔ j = i :=
    ⟨fun e => ((cycleLabel_eq_iff p j i).mp e).eq_of_right hi,
      congrArg (cycleLabel p)⟩
  simpa only [scalarCycleSum_apply,h] using (Fintype.sum_ite_eq' i X)

/-- Put the intended sum in one chosen coordinate per cycle. No averaging. -/
theorem scalarCycleSum_onto (p : Equiv.Perm I) :
    Function.Surjective (scalarCycleSum (K := K) p) := by
  intro y
  let X : I → K := fun i =>
    if i = (cycleLabel p i).out then y (cycleLabel p i) else 0
  refine ⟨X,?_⟩
  funext c
  rw [scalarCycleSum_apply]
  calc
    (∑ i : I, if cycleLabel p i = c then X i else 0) =
        if cycleLabel p c.out = c then X c.out else 0 := by
      apply Finset.sum_eq_single c.out
      · intro i _ hne
        by_cases h : cycleLabel p i = c <;> simp [h,X,hne]
      · simp
    _ = y c := by simp [X,cycleLabel_out p c]

/-- Difference in the pullback direction: at i read X(p i), then subtract X(i). -/
@[expose]
def pullDifference (p : Equiv.Perm I) : (I → K) →ₗ[K] (I → K) where
  toFun X i := X (p i) - X i
  map_add' X Y := by
    funext i
    change (X (p i) + Y (p i)) - (X i + Y i) =
      (X (p i) - X i) + (Y (p i) - Y i)
    rw [add_sub_add_comm]
  map_smul' a X := by
    funext i
    change a * X (p i) - a * X i = a * (X (p i) - X i)
    rw [mul_sub]

omit [Fintype I] in
theorem pullDifference_apply (p : Equiv.Perm I) (X : I → K) (i : I) :
    pullDifference p X i = X (p i) - X i :=
  rfl

private def delta (i : I) (a : K) (j : I) : K := if i = j then a else 0

omit [Fintype I] in
private theorem delta_edge (p : Equiv.Perm I) (i : I) (a : K) :
    delta i a - delta (p i) a ∈ LinearMap.range (pullDifference p) := by
  rw [LinearMap.mem_range]
  refine ⟨delta (p i) a,?_⟩
  funext j
  change ((if p i = p j then a else 0) - (if p i = j then a else 0)) =
    (if i = j then a else 0) - (if p i = j then a else 0)
  simp only [p.injective.eq_iff]

private theorem delta_sameCycle (p : Equiv.Perm I) {i j : I}
    (h : p.SameCycle i j) (a : K) :
    delta i a - delta j a ∈ LinearMap.range (pullDifference p) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero =>
      have hz : delta i a - delta i a ∈ LinearMap.range (pullDifference p) := by
        rw [sub_self]
        exact (LinearMap.range (pullDifference p)).zero_mem
      simpa only [pow_zero,Equiv.Perm.one_apply] using hz
  | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      have hm := (LinearMap.range (pullDifference p)).add_mem ih
        (delta_edge p ((p ^ n) i) a)
      simpa only [sub_add_sub_cancel] using hm

private theorem scalarCycleSum_pullDifference_zero (p : Equiv.Perm I) (X : I → K) :
    scalarCycleSum p (pullDifference p X) = 0 := by
  funext c
  rw [scalarCycleSum_apply]
  change (∑ i : I, if cycleLabel p i = c then X (p i) - X i else 0) = 0
  calc
    _ = (∑ i : I, if cycleLabel p i = c then X (p i) else 0) -
        ∑ i : I, if cycleLabel p i = c then X i else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : cycleLabel p i = c <;> simp [h]
    _ = 0 := by
      have hs : (∑ i : I, if cycleLabel p i = c then X (p i) else 0) =
          ∑ i : I, if cycleLabel p i = c then X i else 0 := by
        simpa only [cycleLabel_step] using
          (Equiv.sum_comp p (fun i : I => if cycleLabel p i = c then X i else 0))
      rw [hs,sub_self]

/-- Telescoping deltas proves the characteristic-free kernel formula.
Neither a cycle length nor the order of p is inverted. -/
theorem ker_scalarCycleSum_eq_range (p : Equiv.Perm I) :
    LinearMap.ker (scalarCycleSum (K := K) p) =
      LinearMap.range (pullDifference (K := K) p) := by
  apply Submodule.ext
  intro X
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hX
    let A : I → (I → K) := fun i =>
      delta i (X i) - delta (cycleLabel p i).out (X i)
    let R := LinearMap.range (pullDifference (K := K) p)
    have ha (i : I) : A i ∈ R :=
      delta_sameCycle p ((cycleLabel_eq_iff p i _).mp (cycleLabel_out p (cycleLabel p i)).symm)
        (X i)
    have hsum : (∑ i : I, A i) ∈ R := R.sum_mem (fun i _ => ha i)
    have hz (i : I) : (∑ j : I, delta (cycleLabel p j).out (X j) i) = 0 := by
      have read (j : I) (e : (cycleLabel p j).out = i) :
          cycleLabel p j = cycleLabel p i :=
        (cycleLabel_out p (cycleLabel p j)).symm.trans (congrArg (cycleLabel p) e)
      by_cases hi : i = (cycleLabel p i).out
      · have matchLabel (j : I) :
            (cycleLabel p j).out = i ↔ cycleLabel p j = cycleLabel p i :=
          ⟨read j,fun e =>
            (congrArg (fun c : Cycle p => c.out) e).trans hi.symm⟩
        have h := congrFun hX (cycleLabel p i)
        change scalarCycleSum p X (cycleLabel p i) = 0 at h
        simpa only [scalarCycleSum_apply,delta,matchLabel] using h
      · apply Finset.sum_eq_zero
        intro j _
        have hne : (cycleLabel p j).out ≠ i := fun e =>
          hi (e.symm.trans (congrArg (fun c : Cycle p => c.out) (read j e)))
        simp only [delta,ite_eq_right hne]
    have he : (∑ j : I, A j) = X := by
      funext i
      rw [Finset.sum_apply]
      change (∑ j : I, (delta j (X j) i - delta (cycleLabel p j).out (X j) i)) = X i
      rw [Finset.sum_sub_distrib,hz i,sub_zero]
      exact Fintype.sum_ite_eq' i X
    rw [he] at hsum
    exact LinearMap.mem_range.mp hsum
  · rintro ⟨Y,rfl⟩
    exact scalarCycleSum_pullDifference_zero p Y

end Order25.ScalarCycleSums
end
