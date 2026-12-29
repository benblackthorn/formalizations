module

public import Cyc22BandSevenMajorityFivePower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Cyc22Prime11SlotRelations

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Polynomial
open scoped BandEight

local notation "F₁₁" => ZMod 11

open Legendre.Kary.Signed.C22PrimeSlotRead (slot_bound slot_zero slot_eval)

noncomputable section

/-- Residue set of the first four positive positions. -/
@[expose] def posKeys (b : Fin 7 → ℕ) : Finset F₁₁ :=
  Finset.univ.image (fun j : Fin 4 => (b (j.castAdd 3) : F₁₁))

/-- Residue set of the last three negative positions. -/
@[expose] def negKeys (b : Fin 7 → ℕ) : Finset F₁₁ :=
  Finset.univ.image (fun j : Fin 3 => (b (Fin.natAdd 4 j) : F₁₁))

private theorem singular_relation (A : Matrix (Fin 7) (Fin 7) F₁₁) (hz : A.det = 0) :
    ∃ g : Fin 7 → F₁₁, g ≠ 0 ∧ ∀ j, ∑ i, g i * A i j = 0 := by
  classical
  by_contra none
  have hi : Function.Injective A.vecMul := by
    intro u v huv
    by_contra ne
    change Matrix.vecMul u A = Matrix.vecMul v A at huv
    have zero : A.vecMul (u-v) = 0 := by rw [Matrix.sub_vecMul,huv,sub_self]
    exact none ⟨u-v,sub_ne_zero.mpr ne,fun j => congrFun zero j⟩
  have unit : IsUnit A := Matrix.vecMul_injective_iff_isUnit.mp hi
  exact ((Matrix.isUnit_iff_isUnit_det A).mp unit).ne_zero hz

/-- The relation is evaluated on the two ordered layers. A
shared residue must satisfy both equations, never just one of them. -/
theorem signed_relation (t : Fin 7 → ℕ) (hz : (leading t).det = 0) :
    ∃ G D : F₁₁[X], G.natDegree ≤ 4 ∧ D.natDegree ≤ 1 ∧
      (∀ z ∈ posKeys t, (G+D).eval z = 0) ∧
      (∀ z ∈ negKeys t, (G-D).eval z = 0) ∧
      (G = 0 → D = 0 → False) := by
  obtain ⟨g,ne,hg⟩ := singular_relation _ hz
  let l (i : Fin 5) := g (i.castAdd 2)
  let s (i : Fin 2) := g (Fin.natAdd 5 i)
  let G := ∑ i : Fin 5, monomial i.val (l i)
  let D := ∑ i : Fin 2, monomial i.val (s i)
  have eval (j : Fin 7) : G.eval (t j : F₁₁) + sideSign j * D.eval (t j : F₁₁) = 0 := by
    have e := hg j
    rw [Fin.sum_univ_add (a := 5) (b := 2)] at e
    rw [show G.eval (t j : F₁₁) = _ from slot_eval l (t j : F₁₁),
      show D.eval (t j : F₁₁) = _ from slot_eval s (t j : F₁₁),Finset.mul_sum]
    simp only [leading,columnPower,Fin.addCases_left,Fin.addCases_right] at e
    refine Eq.trans ?_ e
    apply congrArg (fun y => (∑ i, l i * (t j : F₁₁) ^ i.val) + y)
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (sideSign j) (s i) ((t j : F₁₁) ^ i.val)
  refine ⟨G,D,slot_bound (d := 4) l,slot_bound (d := 1) s,?_,?_,?_⟩
  · intro z hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    have pos : sideSign (j.castAdd 3) = 1 := ite_eq_left j.isLt
    rw [eval_add]
    simpa only [pos,one_mul] using eval (j.castAdd 3)
  · intro z hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    have neg : sideSign (Fin.natAdd 4 j) = -1 :=
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right 4 j.val))
    rw [eval_sub]
    simpa only [neg,neg_one_mul,sub_eq_add_neg] using eval (Fin.natAdd 4 j)
  · intro hg0 hd0
    apply ne
    funext i
    refine Fin.addCases (m := 5) (n := 2) (fun r => ?_) (fun r => ?_) i
    · exact slot_zero l hg0 r
    · exact slot_zero s hd0 r

/-- The two literal equations give a nonzero polynomial pair in the
common convention: U vanishes on P, U+W vanishes on N. -/
theorem signed_pair (t : Fin 7 → ℕ) (hz : (leading t).det = 0) :
    ∃ U W : F₁₁[X], U.natDegree ≤ 4 ∧ W.natDegree ≤ 1 ∧
      (∀ z ∈ posKeys t, U.eval z = 0) ∧ (∀ z ∈ negKeys t, (U+W).eval z = 0) ∧
      (U = 0 → W = 0 → False) := by
  obtain ⟨G,D,g4,d1,p,n,ne⟩ := signed_relation t hz
  have du := (natDegree_add_le G D).trans (max_le g4 (d1.trans (by decide)))
  have dw : (-(D+D)).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_add_le D D).trans (max_le d1 d1)
  refine ⟨G+D,-(D+D),du,dw,p,?_,?_⟩
  · rw [show G+D + -(D+D) = G-D by ring]
    exact n
  · intro hu hw
    have d0 : D = 0 := by
      have h : (2 : F₁₁[X])*D = 0 := by rw [two_mul]; exact neg_eq_zero.mp hw
      have h2 : (2 : F₁₁[X]) ≠ 0 := by
        intro e
        have bad := congrArg (constantCoeff : F₁₁[X] →+* F₁₁) e
        rw [map_ofNat,map_zero] at bad
        exact (by decide : (2 : F₁₁) ≠ 0) bad
      exact (mul_eq_zero.mp h).resolve_left h2
    exact ne (by simpa only [d0,add_zero] using hu) d0

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
