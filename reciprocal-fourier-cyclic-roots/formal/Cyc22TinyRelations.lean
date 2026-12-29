module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

noncomputable section
namespace Cyc22Tiny11.Integral

open scoped BigOperators Classical

variable {I L : Type} [Fintype I] [CommRing L]

/-- Linear form with integer coefficients transported by the specified ring map. -/
@[expose] def form (e : ℤ →+* L) (a : I → ℤ) (X : I → L) : L := ∑ j, e (a j) * X j

/-- Every integer relation on the finite tuple X is preserved by y. -/
@[expose] def Preserves (e : ℤ →+* L) (X : I → L) (y : I → ℤ) : Prop :=
  ∀ a, form e a X = 0 → form (RingHom.id ℤ) a y = 0

/-- Indicator of a single position in an integer relation. -/
@[expose] def spike (i j : I) : ℤ := if j = i then 1 else 0

theorem coordinate (e : ℤ →+* L) (X : I → L) (i : I) :
    form e (spike i) X = X i := by
  calc
    _ = ∑ j, if j = i then X i else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst j
        simp [spike]
      · simp [spike,h]
    _ = X i := by simp

theorem free_coordinate (a : I → ℤ) (i : I) :
    form (RingHom.id ℤ) a (spike i) = a i := by
  change (∑ j, a j * spike i j) = _
  simp [spike,mul_ite]

/-- Vector with the indicated coordinate set to zero. -/
@[expose] def erase (i : I) (X : I → L) (j : I) := if j = i then 0 else X j

private theorem erased (e : ℤ →+* L) (i : I) (X : I → L)
    (a : I → ℤ) (h : a i = 0) : form e a (erase i X) = form e a X := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp only [h,map_zero,zero_mul]
  · simp only [erase,ite_eq_right hj]

private def remove (i : I) (a b : I → ℤ) (j : I) := a i * b j - b i * a j

private theorem remove_form (e : ℤ →+* L) (i : I) (a b : I → ℤ) (X : I → L) :
    form e (remove i a b) X = e (a i) * form e b X - e (b i) * form e a X := by
  simp only [form,remove,map_sub,map_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Vector scaled at the pivot and corrected there by subtracting the linear form. -/
@[expose] def repair (i : I) (a y : I → ℤ) (j : I) : ℤ :=
  a i * y j - (if j = i then form (RingHom.id ℤ) a y else 0)

private theorem repair_form (i : I) (a b y : I → ℤ) :
    form (RingHom.id ℤ) b (repair i a y) =
      a i * form (RingHom.id ℤ) b y - b i * form (RingHom.id ℤ) a y := by
  have main : (∑ j, b j * (a i * y j)) = a i * form (RingHom.id ℤ) b y := by
    change _ = a i * ∑ j, b j * y j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ j, b j * repair i a y j) = _
  simp only [repair,mul_sub,Finset.sum_sub_distrib]
  rw [main]
  simp [mul_ite]

theorem restore (e : ℤ →+* L) (X : I → L) (i : I) (a y : I → ℤ)
    (ha : form e a X = 0) (hy : Preserves e (erase i X) y) :
    Preserves e X (repair i a y) := by
  intro b hb
  have gone : remove i a b i = 0 := by unfold remove; ring
  have hit : form e (remove i a b) X = 0 := by
    simp only [remove_form,ha,hb,mul_zero,sub_zero]
  have out := hy _ ((erased e i X _ gone).trans hit)
  rw [remove_form] at out
  exact (repair_form i a b y).trans out

theorem repaired_live (e : ℤ →+* L) (X : I → L) (i : I) (a y : I → ℤ)
    (ai : a i ≠ 0) (ny : y ≠ 0) (hy : Preserves e (erase i X) y) :
    repair i a y ≠ 0 := by
  have yi : y i = 0 := by
    have h := hy (spike i) (by rw [coordinate]; simp [erase])
    rw [coordinate] at h
    exact h
  intro dead
  apply ny
  funext j
  change y j = 0
  by_cases h : j = i
  · rw [h,yi]
  have cut : a i * y j = 0 := by simpa [repair,h] using congrFun dead j
  exact (mul_eq_zero.mp cut).resolve_left ai

end Cyc22Tiny11.Integral
end
