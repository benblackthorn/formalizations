module

public import ConductorDescent.Support.Nineteen.RectangleBudget
public import ConductorDescent.Support.Nineteen.EraseCycles
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Interval.Realization
import ConductorDescent.Support.Deletion
import ConductorDescent.Boundary.Splitting
import Mathlib.Tactic.LinearCombination

/-!
# Deleting the long prime in one or both rows
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)

variable {k q s r u : ℕ} {A B : Row} {R : Lags} {a b η θ : ℂ}

theorem mixed_collapse (hk : 0 < k) (qp : q.Prime) (sp : s.Prime)
    (diff : q ≠ s) (dq : q ∣ k) (ds : s ∣ k) (hb : b ∈ roots k)
    (form : rowBag (completedRow A) = cycleBag q a + cycleBag s b ∨
      rowBag A = {1} + (cycleBag q a + cycleBag s b)) :
    Signed A ∧ Collapsed k s A (deletePrimary k s b) := by
  have sum : (cycleBag q a + cycleBag s b).sum = 0 := by
    rw [Multiset.sum_add,cycle_sum qp,cycle_sum sp,add_zero]
  have image : ((cycleBag q a + cycleBag s b).map (deletePrimary k s)).sum =
      s * deletePrimary k s b := by
    rw [Multiset.map_add,Multiset.sum_add,
      delete_other_cycle hk sp ds qp dq diff,cycle_sum qp,zero_add,
      delete_cycle hk sp ds (letter_ne_zero hk.ne' hb),Multiset.sum_replicate,nsmul_eq_mul]
  have row : rowSum A = (rowBag A).sum := rfl
  have projected : rowSum (deletePrimary k s ∘ A) =
      ((rowBag A).map (deletePrimary k s)).sum := by rw [rowBag,Multiset.map_map]; rfl
  rcases form with e | e
  · rw [Interval.Assembly.completed] at e
    have ne : rowSum A = -1 := by
      rw [row]
      apply eq_neg_of_add_eq_zero_right
      rw [← Multiset.sum_cons,e,sum]
    refine ⟨.inl ne,delete_root s hb,?_⟩
    rw [projected,ne,← image,← e,Multiset.map_cons,Multiset.sum_cons,delete_one,
      ← add_assoc,neg_add_cancel,zero_add]
  have pos : rowSum A = 1 := by
    rw [row,e,Multiset.sum_add,Multiset.sum_singleton,sum,add_zero]
  refine ⟨.inr pos,delete_root s hb,?_⟩
  rw [projected,pos,e,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton,delete_one,image]

theorem Mixed.data (mixed : Mixed k q s A) (pair : Pair k A B) :
    (q = 7 ∧ s = 13 ∧ rowSum A = -1 ∨
      q = 5 ∧ s = 13 ∧ rowSum A = 1 ∨ q = 7 ∧ s = 11 ∧ rowSum A = 1) ∧
    ∃ η, Collapsed k s A η := by
  obtain ⟨P⟩ := mixed.divide pair
  obtain ⟨_,_,dq,ds,_⟩ := P.form.form
  obtain ⟨a,_,b,hb,form⟩ := mixed
  have eq : rowBag (completedRow A) = cycleBag q a + cycleBag s b ∨
      rowBag A = {1} + (cycleBag q a + cycleBag s b) := by
    rcases form with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
    · exact .inl e
    · exact .inr (e.trans (add_assoc _ _ _))
    exact .inr (e.trans (add_assoc _ _ _))
  refine ⟨?_,_,(mixed_collapse pair.odd.pos P.form.left P.form.right P.ne dq ds hb eq).2⟩
  have row : rowSum A = (rowBag A).sum := rfl
  rcases form with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
  · refine .inl ⟨rfl,rfl,?_⟩
    rw [row]
    apply eq_neg_of_add_eq_zero_right
    rw [Interval.Assembly.completed] at e
    rw [← Multiset.sum_cons,e,Multiset.sum_add,cycle_sum P.form.left,
      cycle_sum P.form.right,add_zero]
  · refine .inr (.inl ⟨rfl,rfl,?_⟩)
    simp only [row,e,Multiset.sum_add,Multiset.sum_singleton,cycle_sum P.form.left,
      cycle_sum P.form.right,add_zero]
  refine .inr (.inr ⟨rfl,rfl,?_⟩)
  simp only [row,e,Multiset.sum_add,Multiset.sum_singleton,cycle_sum P.form.left,
    cycle_sum P.form.right,add_zero]

theorem Mixed.signed (mixed : Mixed k q s A) (pair : Pair k A B) : Signed A := by
  have h := (mixed.data pair).1
  unfold Signed
  tauto

theorem Collapsed.square (hk : k ≠ 0) (h : Collapsed k s A η) (sign : Signed A) :
    ((‖rowSum (deletePrimary k s ∘ A)‖ ^ 2 : ℝ) : ℂ) =
      1 + s * (s + rowSum A * (η + star η)) := by
  have sq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have unit : η * star η = 1 := by
    rw [star_eq_inv hk h.1,mul_inv_cancel₀ (letter_ne_zero hk h.1)]
  rw [sq,h.2,star_add,star_mul,star_natCast]
  rcases sign with ne | pos
  · rw [ne,star_neg,star_one]
    linear_combination (s : ℂ)^2 * unit
  rw [pos,star_one]
  linear_combination (s : ℂ)^2 * unit

theorem one_phase (pair : Pair k A B) (lags : InverseLags k A B R)
    (sp : s.Prime) (ds : s ∣ k) (a : Signed A) (h : Collapsed k s A η)
    (neg : rowSum (deletePrimary k s ∘ B) = -1) :
    phaseTotal k s R id = s + rowSum A * (η + star η) := by
  have e := phases_eq pair lags sp ds
  rw [Complex.ofReal_add,h.square pair.hk a,neg,norm_neg,norm_one,one_pow,Complex.ofReal_one] at e
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr sp.ne_zero : (s : ℂ) ≠ 0)
  linear_combination -e

theorem two_phases (pair : Pair k A B) (lags : InverseLags k A B R)
    (sp : s.Prime) (ds : s ∣ k) (a : Signed A) (h : Collapsed k s A η)
    (b : Signed B) (g : Collapsed k s B θ) :
    phaseTotal k s R id = 2 * s + rowSum A * (η + star η) + rowSum B * (θ + star θ) := by
  have e := phases_eq pair lags sp ds
  rw [Complex.ofReal_add,h.square pair.hk a,g.square pair.hk b] at e
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr sp.ne_zero : (s : ℂ) ≠ 0)
  linear_combination -e

end Order19

end ConductorDescent.Statements
