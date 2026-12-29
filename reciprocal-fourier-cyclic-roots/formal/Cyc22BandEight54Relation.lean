module

public import Cyc22BandEight64NoHoleShoreSets
public import Cyc22BandEight54Leading
import Mathlib.Algebra.BigOperators.Fin
import Cyc22Prime11SlotRelations

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

open Legendre.Kary.Signed.C22PrimeSlotRead (slot_bound slot_zero slot_eval singular_relation)

/-- The relation is evaluated on the two ordered half-lists. A
shared residue must satisfy both equations, never just one of them. -/
theorem signed_relation (t : Fin 8 → F₁₁) (hz : (signedLeading t).det = 0) :
    ∃ G D : F₁₁[X], G.natDegree ≤ 4 ∧ D.natDegree ≤ 2 ∧
      (∀ z ∈ evenSet t, (G+D).eval z = 0) ∧
      (∀ z ∈ oddSet t, (G-D).eval z = 0) ∧
      (G = 0 → D = 0 → False) := by
  obtain ⟨g,ne,hg⟩ := singular_relation _ hz
  let l (i : Fin 5) := g (i.castAdd 3)
  let s (i : Fin 3) := g (Fin.natAdd 5 i)
  let G := ∑ i : Fin 5, monomial i.val (l i)
  let D := ∑ i : Fin 3, monomial i.val (s i)
  have eval (j : Fin 8) : G.eval (t j) + FullSigned.slotSign j * D.eval (t j) = 0 := by
    have e := hg j
    rw [Fin.sum_univ_add (a := 5) (b := 3)] at e
    rw [show G.eval (t j) = _ from slot_eval l (t j),
      show D.eval (t j) = _ from slot_eval s (t j),Finset.mul_sum]
    simp only [signedLeading,Fin.addCases_left,Fin.addCases_right] at e
    refine Eq.trans ?_ e
    apply congrArg (fun y => (∑ i, l i * t j ^ i.val) + y)
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm (FullSigned.slotSign j) (s i) (t j ^ i.val)
  refine ⟨G,D,slot_bound (d := 4) l,slot_bound (d := 2) s,?_,?_,?_⟩
  · intro z hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    have pos : FullSigned.slotSign (j.castAdd 4) = 1 := ite_eq_left j.isLt
    rw [eval_add]
    simpa only [pos,one_mul] using eval (j.castAdd 4)
  · intro z hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    have neg : FullSigned.slotSign (Fin.natAdd 4 j) = -1 :=
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right 4 j.val))
    rw [eval_sub]
    simpa only [neg,neg_one_mul,sub_eq_add_neg] using eval (Fin.natAdd 4 j)
  · intro hg0 hd0
    apply ne
    funext i
    refine Fin.addCases (m := 5) (n := 3) (fun r => ?_) (fun r => ?_) i
    · exact slot_zero l hg0 r
    · exact slot_zero s hd0 r

/-- The two literal equations give a nonzero polynomial pair in the
common convention: U vanishes on P, U+W vanishes on N. -/
theorem signed_pair (t : Fin 8 → F₁₁) (hz : (signedLeading t).det = 0) :
    ∃ U W : F₁₁[X], U.natDegree ≤ 4 ∧ W.natDegree ≤ 2 ∧
      (∀ z ∈ evenSet t, U.eval z = 0) ∧ (∀ z ∈ oddSet t, (U+W).eval z = 0) ∧
      (U = 0 → W = 0 → False) := by
  obtain ⟨G,D,g5,d1,p,n,ne⟩ := signed_relation t hz
  have du := (natDegree_add_le G D).trans (max_le g5 (d1.trans (by decide)))
  have dw : (-(D+D)).natDegree ≤ 2 := by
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

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
