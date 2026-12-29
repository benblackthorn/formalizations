module

public import Cyc22SquareFullCounts
public import Cyc22SquareKeys
import Cyc22SixColumnNormalize
import Cyc22PaleySixFieldPascal
import Cyc22PaleyEightNoSpareSixSplit
import Cyc22PaleyEightFieldRank

/-!
# The ordered five and four columns of the actual six-majority branch
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- β indexes the five physical sites. If it is the odd layer, negate
the entire affine pencil, not just its linear coefficient. -/
theorem columns (p : (U,V) ∈ positiveSites q 8 9) (m : majority U = 6)
    (d : doubles V = 0) :
    ∃ (β δ : Fin 2) (z l : F), β.val + δ.val = 1 ∧ l ≠ 0 ∧
      (∀ r : F, z+l*r ∈ keys V β ↔ r^5 = -1) ∧
      (∀ r : F, z+l*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) := by
  have hs := (EightField.NoSpare.six_split p m).1
  have hr := EightField.nine_rank p
  rw [positiveSites,Finset.mem_filter] at p
  have hU : U.card = 8 := (mem_shape.mp p.1).1
  have hV : V.card = 9 := (mem_shape.mp p.1).2
  have hu : (keys V 0 ∪ keys V 1).card = 9 := by
    have h := key_sizes V
    rw [d,add_zero,hV] at h
    exact h
  have hm := (key_majority V).trans hs
  have ht := key_total V
  obtain ⟨A,B,ha,hb,hb0,hplus,hminus⟩ := SixField.actual_fault
    (q := q) (U := U) (V := V) (a := 6) (b := 2)
    (by omega) m.symm (by decide) (by omega) (by omega)
  by_cases he : (keys V 0).card = 5
  · have ho : (keys V 1).card = 4 := by omega
    let f : Oriented (keys V 0) (keys V 1) :=
      ⟨A,B,1,one_ne_zero,ha,hb,hb0,
        fun i hi => by rw [one_mul]; exact hplus i hi,
        fun i hi => by rw [one_mul]; exact hminus i hi⟩
    obtain ⟨z,l,hl,hc,hd⟩ := pattern f he ho hu
    exact ⟨0,1,z,l,rfl,hl,hc,hd⟩
  · have ho : (keys V 1).card = 5 := by omega
    have hf : (keys V 0).card = 4 := by omega
    let f : Oriented (keys V 1) (keys V 0) :=
      ⟨A,B,-1,by decide,ha,hb,hb0,
        fun i hi => by rw [neg_one_mul,← sub_eq_add_neg]; exact hminus i hi,
        fun i hi => by rw [neg_one_mul,sub_neg_eq_add]; exact hplus i hi⟩
    obtain ⟨z,l,hl,hc,hd⟩ := pattern f ho hf (by rw [Finset.union_comm]; exact hu)
    exact ⟨1,0,z,l,rfl,hl,hc,hd⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
