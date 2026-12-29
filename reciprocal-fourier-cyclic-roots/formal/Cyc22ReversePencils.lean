module

public import Cyc22ReverseDelete

/-! The compulsory seven-plus-two pencil and its second witness. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

open Polynomial

variable {U V : Shore} {q : C22ProjectiveRoot} {M N : Finset F} {a b : ℕ}

private theorem drop_both (hp : (U,V) ∈ positiveSites q 9 10) (hu : doubles U = 0)
    (s t : Fin 2) (hst : s ≠ t) (hs : (keys V s).card = majority V)
    (ht : (keys V t).card + majority V = 10) (hc : majority V = 7 ∨ majority V = 8) :
    SixField.Fault 7 2 (keys U 0) (keys U 1) ∧
      (SixField.Fault 6 3 (keys U 0) (keys U 1) ∨
       SixField.Fault 8 1 (keys U 0) (keys U 1)) := by
  rcases hc with h | h
  · exact ⟨fault_drop hp hu t s hst.symm (a:=2) (b:=7) (by omega) (by omega) rfl,
      .inl (fault_drop hp hu s t hst (a:=6) (b:=3) (by omega) (by omega) rfl)⟩
  exact ⟨fault_drop hp hu s t hst (a:=7) (b:=2) (by omega) (by omega) rfl,
    .inr (fault_drop hp hu t s hst.symm (a:=1) (b:=8) (by omega) (by omega) rfl)⟩

theorem actual_pencils (hp : (U,V) ∈ positiveSites q 9 10)
    (hm : majority U = 5) (hu : doubles U = 0) :
    SixField.Fault 7 2 (keys U 0) (keys U 1) ∧
      (SixField.Fault 6 3 (keys U 0) (keys U 1) ∨
       SixField.Fault 8 1 (keys U 0) (keys U 1)) := by
  have h := size_cases hp hm
  have hc : majority V = 7 ∨ majority V = 8 := by omega
  have hv := (key_total V).trans (shape_and_rank hp).2.1
  have hd := key_majority V
  by_cases he : (keys V 0).card = majority V
  · exact drop_both hp hu 0 1 (by decide) he (by omega) hc
  exact drop_both hp hu 1 0 (by decide) (by omega) (by omega) hc

/-- First input is always the larger row layer. -/
abbrev SignedPencil (M N : Finset F) (a b : ℕ) : Prop :=
  ∃ A B : Polynomial F, A.natDegree < a ∧ B.natDegree < b ∧ B ≠ 0 ∧
    (∀ i ∈ M, A.eval i + B.eval i = 0) ∧ (∀ i ∈ N, A.eval i - B.eval i = 0)

theorem orient (ha : 0 < a) (hb : 0 < b)
    (hf : SixField.Fault a b M N ∨ SixField.Fault a b N M) : SignedPencil M N a b := by
  rcases hf with ⟨A,B,hA,hB,hne,hM,hN⟩ | ⟨A,B,hA,hB,hne,hN,hM⟩
  · exact ⟨A,B,below_nat ha hA,below_nat hb hB,hne,hM,hN⟩
  refine ⟨A,-B,below_nat ha hA,by rw [natDegree_neg]; exact below_nat hb hB,
    neg_ne_zero.mpr hne,?_,?_⟩
  · intro i hi; rw [eval_neg, ← sub_eq_add_neg]; exact hM i hi
  intro i hi; rw [eval_neg, sub_neg_eq_add]; exact hN i hi

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
