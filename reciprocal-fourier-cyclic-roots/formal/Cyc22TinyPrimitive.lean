module

public import Cyc22TinyRelations
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

noncomputable section
namespace Cyc22Tiny11.Integral

open scoped BigOperators Classical

variable {I L : Type} [Fintype I] [Field L]

private theorem remaining (e : ℤ →+* L) (inj : Function.Injective e) (X : I → L)
    (nx : X ≠ 0) (i : I) (a : I → ℤ) (ai : a i ≠ 0) (ha : form e a X = 0) :
    erase i X ≠ 0 := by
  intro gone
  have off (j : I) (h : j ≠ i) : X j = 0 := by
    simpa [erase,h] using congrFun gone j
  have one : form e a X = e (a i) * X i := by
    calc
      _ = ∑ j, if j = i then e (a i) * X i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst j
          simp
        · simp [h,off j h]
      _ = _ := by simp
  have nz : e (a i) ≠ 0 := fun h => ai (inj (h.trans (map_zero e).symm))
  have xi := (mul_eq_zero.mp (one.symm.trans ha)).resolve_left nz
  apply nx
  funext j
  by_cases h : j = i
  · subst j
    exact xi
  · exact off j h

private theorem extract_on (e : ℤ →+* L) (inj : Function.Injective e) (S : Finset I)
    (X : I → L) (nx : X ≠ 0) (outside : ∀ j, j ∉ S → X j = 0) :
    ∃ y : I → ℤ, y ≠ 0 ∧ Preserves e X y := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    exact False.elim (nx (funext fun j => outside j (by simp)))
  | @insert i S _fresh ih =>
    by_cases hit : ∃ a : I → ℤ, a i ≠ 0 ∧ form e a X = 0
    · obtain ⟨a,ai,ha⟩ := hit
      have out (j : I) (h : j ∉ S) : erase i X j = 0 := by
        by_cases ji : j = i
        · simp [erase,ji]
        · have ho := outside j (by simp [ji,h])
          simp [erase,ji,ho]
      obtain ⟨y,ny,hy⟩ := ih (erase i X) (remaining e inj X nx i a ai ha) out
      exact ⟨repair i a y,repaired_live e X i a y ai ny hy,restore e X i a y ha hy⟩
    · refine ⟨spike i,?_,?_⟩
      · intro dead
        have h : (1 : ℤ) = 0 := by simpa [spike] using congrFun dead i
        exact one_ne_zero h
      · intro a ha
        rw [free_coordinate]
        by_contra ai
        exact hit ⟨a,ai,ha⟩

private theorem halve (e : ℤ →+* L) (X : I → L) (y z : I → ℤ)
    (hy : Preserves e X y) (eq : ∀ j, y j = 2 * z j) : Preserves e X z := by
  intro a ha
  have ev : form (RingHom.id ℤ) a y = 2 * form (RingHom.id ℤ) a z := by
    change (∑ j, a j * y j) = 2 * ∑ j, a j * z j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq]
    ring
  have hit := ev.symm.trans (hy a ha)
  exact (mul_eq_zero.mp hit).resolve_left (by decide)

/-- Bound one live coefficient. Simultaneously removing a common factor two
    preserves every relation, while the bound on that coefficient strictly drops. -/
private theorem make_odd (e : ℤ →+* L) (X : I → L) (i : I) (n : ℕ)
    (y : I → ℤ) (hy : Preserves e X y) (nz : y i ≠ 0)
    (lo : -(n : ℤ) ≤ y i) (hi : y i ≤ (n : ℤ)) :
    ∃ z : I → ℤ, Preserves e X z ∧ ∃ j m, z j = 2*m+1 := by
  induction n generalizing y with
  | zero =>
    apply False.elim
    apply nz
    simp only [Nat.cast_zero,neg_zero] at lo hi
    exact le_antisymm hi lo
  | succ n ih =>
    by_cases odd : ∃ j m, y j = 2*m+1
    · exact ⟨y,hy,odd⟩
    let z (j : I) := y j / 2
    have eq (j : I) : y j = 2 * z j := by
      have no : y j ≠ 2 * (y j / 2) + 1 := fun h => odd ⟨j,y j / 2,h⟩
      unfold z
      have dvd := Int.emod_add_mul_ediv (y j) 2
      have rlo := Int.emod_nonneg (y j) (show (2 : ℤ) ≠ 0 by decide)
      have rhi := Int.emod_lt_of_pos (y j) (show (0 : ℤ) < 2 by decide)
      by_cases z0 : y j % 2 = 0
      · linarith only [dvd,z0]
      have one : (0 : ℤ) + 1 ≤ y j % 2 := Int.add_one_le_of_lt (lt_of_le_of_ne rlo (Ne.symm z0))
      have two : y j % 2 + 1 ≤ 2 := Int.add_one_le_of_lt rhi
      exact False.elim (no (by linarith only [one,two,dvd]))
    have step := eq i
    rw [Nat.cast_succ] at lo hi
    have base : 0 ≤ (n : ℤ) := Nat.cast_nonneg _
    exact ih z (halve e X y z hy eq)
      (by intro h; apply nz; rw [step,h,mul_zero])
      (by by_contra h; have t := Int.add_one_le_of_lt (lt_of_not_ge h);
            linarith only [t,base,step,lo])
      (by by_contra h; have t := Int.add_one_le_of_lt (lt_of_not_ge h);
            linarith only [t,base,step,hi])

theorem primitive (e : ℤ →+* L) (inj : Function.Injective e) (X : I → L) (nx : X ≠ 0) :
    ∃ z : I → ℤ, Preserves e X z ∧ ∃ j m, z j = 2*m+1 := by
  obtain ⟨y,ny,hy⟩ := extract_on e inj Finset.univ X nx
    (fun j h => False.elim (h (Finset.mem_univ j)))
  have live : ∃ i, y i ≠ 0 := by
    by_contra no
    apply ny
    funext i
    change y i = 0
    by_contra nz
    exact no ⟨i,nz⟩
  obtain ⟨i,hi⟩ := live
  have bound : 0 ≤ ((y i).natAbs : ℤ) := Nat.cast_nonneg _
  exact make_odd e X i (y i).natAbs y hy hi
    (by rcases Int.natAbs_eq (y i) with h | h <;> linarith only [h,bound])
    (by rcases Int.natAbs_eq (y i) with h | h <;> linarith only [h,bound])

end Cyc22Tiny11.Integral
end
