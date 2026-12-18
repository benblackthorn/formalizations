module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.InventoryExamples
import ConductorDescent.Support.Nineteen.ColumnRanks
import ConductorDescent.Support.Nineteen.DirectedColumns
import ConductorDescent.Support.Nineteen.ConstantMoment
import ConductorDescent.Support.Nineteen.ProbePositions
import ConductorDescent.Support.Nineteen.UnusedBlocks

/-!
# Symmetric, directed and missing contributions
-/

public section

namespace ConductorDescent.Examples.AtNineteen

open Statements Statements.Order19 Boundary Finset
open scoped Classical

local notation "S₀" => ({0,1,3} : Finset (Fin 7))

/-- Three symmetric columns at the difference triple cannot add to a constant. -/
theorem three_symmetric :
    ∃ d, (∑ i ∈ S₀, (symmetricColumn false i d : ZMod 19)) ≠
      ∑ i ∈ S₀, (symmetricColumn false i 0 : ZMod 19) := by
  by_contra! eq
  have h := symmetric_independence_at_nineteen.2.2 false S₀ (by decide)
    (fun _ => 1) (∑ i ∈ S₀, (symmetricColumn false i 0 : ZMod 19))
      (by simpa using eq) 0 (by decide)
  exact (by decide : (1 : ZMod 19) ≠ 0) h

local notation "D₀" => ({(false, 0), (true, 0), (false, 3)} : Finset (Bool × Fin 7))

/-- Mix a reflected column with two forward translates. -/
theorem three_directed :
    ∃ d, (∑ i ∈ D₀, (directedColumn true i d : ZMod 19)) ≠
      ∑ i ∈ D₀, (directedColumn true i 0 : ZMod 19) := by
  by_contra! eq
  have h := (directed_independence_at_nineteen.2 true).2.2 D₀
    (by decide) (fun _ => 1) (∑ i ∈ D₀, (directedColumn true i 0 : ZMod 19))
    (by simpa using eq) (true, 0) (by decide)
  exact (by decide : (1 : ZMod 19) ≠ 0) h
private theorem two (a : ZMod 19) (h : a + a = 0) : a = 0 := by
  revert a
  decide +kernel

private theorem unit_mark : ∀ z ∈ ({1} : Multiset ℂ), z ∈ roots 7 := by
  intro z hz
  rw [Multiset.mem_singleton] at hz
  exact hz.symm ▸ one_pow _

/-- The sum at each pair of inverse sites cancels. This gives a nonconstant
row on which both constant-moment tests hold before any shape assumption. -/
theorem even_test :
    ∃ B : Row, B 1 ≠ B (.ofAdd 1) ∧ ConstantMoment B (seventhBag S₀) ∧
      ConstantMoment B (seventhBag S₀ᶜ) ∧ ¬ B₃ 35 S₀ B := by
  let B : Row := fun i => if i = 1 then 1 else root 7
  have even (i : Time) : B i⁻¹ = B i := by simp [B]
  have zero (D : Multiset ℂ) (w : ℂ) : moment B D univ w = 0 := by
    apply two
    let f := fun i : Time => i.toAdd * ((D.count (w * B i) : ZMod 19) - D.count (w⁻¹ * B i))
    change (∑ i, f i) + (∑ i, f i) = 0
    have eq := Equiv.sum_comp (Equiv.inv Time) f
    nth_rw 1 [← eq]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => by simp [f,even]
  have test (D : Multiset ℂ) : ConstantMoment B D :=
    fun _ _ _ _ _ => ⟨0,fun _ _ => by rw [variation,zero,zero,sub_self]⟩
  have h := coincident_pentagons_at_nineteen 35 (by decide) _ triple B
  refine ⟨B,?_,test _,test _,h.2 (test _)⟩
  have ne : (Multiplicative.ofAdd (1 : ZMod 19)) ≠ 1 := by decide
  simpa [B,ne] using ((root_primitive 7 (by decide)).ne_one (by decide)).symm

/-- Inverse nonidentity probes on the standard pentagon contribute twice
the same site difference at the identity of the seventh roots. -/
theorem opposite_probes :
    ∃ B : Row, ∃ X, atSites B X = cycleBag 5 1 ∧
      variation B {1} X (root 5) (root 5)⁻¹ 1 ≠ 0 := by
  obtain ⟨B,X,h⟩ := place_part (cycleBag 5 1) (by rw [card_cycleBag]; decide)
  have prim := root_primitive 5 (by decide)
  obtain ⟨x,_,t,_,ne,_,_,read⟩ := symmetric_contributions_at_nineteen _ unit_mark B X
    1 (one_pow _) (.inl h) (root 5) prim.pow_eq_one (prim.ne_one (by decide))
  refine ⟨B,X,h,?_⟩
  rw [read 1 (one_pow _)]
  simp only [div_one,Multiset.count_singleton_self,Nat.cast_one,mul_add,mul_one]
  intro e
  exact ne (Multiplicative.toAdd.injective (sub_eq_zero.mp (two _ e)))

/-- At a translate with an eleventh-root centre only one direction contributes. -/
theorem forward_probe :
    ∃ B : Row, ∃ X, atSites B X = cycleBag 5 (root 11) ∧
      variation B {1} X (root 11) (root 11 * root 5) 1 ≠ 0 := by
  obtain ⟨B,X,h⟩ := place_part (cycleBag 5 (root 11)) (by rw [card_cycleBag]; decide)
  have prim := root_primitive 5 (by decide)
  have e := root_primitive 11 (by decide)
  have nw := e.ne_zero (by decide)
  have nv := mul_ne_zero nw (prim.ne_zero (by decide))
  have ne : root 11 ≠ root 11 * root 5 := by
    intro eq
    exact prim.ne_one (by decide) (mul_left_cancel₀ nw (by rw [← eq,mul_one]))
  have same : root 11 / (root 11 * root 5) ∈ roots 5 := by
    change (root 11 / (root 11 * root 5)) ^ 5 = 1
    rw [div_pow,mul_pow,prim.pow_eq_one,mul_one,div_self (pow_ne_zero 5 nw)]
  have away : root 11 ^ 35 ≠ ((root 11)⁻¹) ^ 35 := by
    intro eq
    rw [inv_pow] at eq
    have impossible : root 11 ^ 70 = 1 := by
      rw [show (70 : ℕ) = 35 + 35 by decide,pow_add,congrArg (root 11 ^ 35 * ·) eq,
        mul_inv_cancel₀ (pow_ne_zero _ nw)]
    exact (by decide : ¬ 11 ∣ 70) ((e.pow_eq_one_iff_dvd _).mp impossible)
  obtain ⟨x,_,t,_,diff,_,_,read⟩ := (directed_contributions_at_nineteen _ unit_mark
    B X _ _ nw nv ne same away 1 (one_pow _)).1 (by rwa [one_mul])
  refine ⟨B,X,h,?_⟩
  rw [read 1 (one_pow _)]
  simp only [Multiset.count_singleton_self,Nat.cast_one,mul_one]
  exact sub_ne_zero.mpr (fun e => diff (Multiplicative.toAdd.injective e))

/-- Avoid the entire seven-cycle using a fifth-root probe different from one. -/
theorem avoided_block :
    ∃ B : Row, ∃ X, atSites B X = cycleBag 7 1 ∧
      ∃ w ∈ roots 5, w ≠ 1 ∧ variation B {1} X w w⁻¹ 1 = 0 := by
  obtain ⟨B,X,h⟩ := place_part (cycleBag 7 1) (by rw [card_cycleBag]; decide)
  obtain ⟨w,hw,ne,_,_,eq⟩ := (other_contributions_at_nineteen _ unit_mark B X).2.2
    1 one_ne_zero h
  exact ⟨B,X,h,w,hw,ne,eq _ (one_pow _)⟩

end ConductorDescent.Examples.AtNineteen
