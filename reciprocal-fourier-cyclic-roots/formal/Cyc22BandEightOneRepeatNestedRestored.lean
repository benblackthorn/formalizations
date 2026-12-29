module

public import Cyc22BandEightOneRepeatB3Restored
public import Cyc22BandEightOneRepeatNestedIntegerReadback

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open Polynomial
open ZeroRepeat (omittedCols inverseEvaluationRoot)
open scoped Classical

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

/-- Bind the actual nested chart to the same normalized physical
column sets. The short row pair lies inside the majority row set. -/
private theorem nested_structure (A : OneRepeatNormalizedChart)
    (hOutside : A.h ∉ ({-1,1} : Finset K))
    (disZ : Disjoint A.Z ({-1,1} : Finset K)) (dis : Disjoint A.H A.N)
    (hz : A.Z.card=5) (ha : A.H.card=4) :
    (A.Zᶜ : Finset K).card=6 ∧ (A.Zᶜ ∩ normalizedEndpoints).card=2 ∧
      A.C.card=5 ∧ A.N.card=3 ∧ A.C∩A.N={A.h} ∧
      omittedCols A.C A.N=A.H ∧ A.N.erase A.h={-1,1} := by
  let E : Finset K := {-1,1}
  have hE : A.h ∉ E := hOutside
  have nread : A.N=insert A.h E := by rw [OneRepeatNormalizedChart.N,normalizedEndpoints_read]
  have hN : A.h ∈ A.N := by rw [nread]; exact Finset.mem_insert_self _ _
  have cc : A.C=insert A.h ((A.H ∪ A.N)ᶜ) := rfl
  have hc : A.h ∈ A.C := by rw [cc]; exact Finset.mem_insert_self _ _
  have cN : A.C∩A.N={A.h} := by
    ext w
    rw [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨cw,nw⟩
      rw [cc] at cw
      rcases Finset.mem_insert.mp cw with e | out
      · exact e
      · exact (Finset.mem_compl.mp out (Finset.mem_union_right _ nw)).elim
    · intro eq
      subst w
      exact ⟨hc,hN⟩
  have union : A.C ∪ A.N = A.Hᶜ := by
    ext w
    rw [Finset.mem_union,Finset.mem_compl]
    constructor
    · rintro (cw | nw)
      · rw [cc] at cw
        rcases Finset.mem_insert.mp cw with e | out
        · exact fun wh => Finset.disjoint_left.mp dis wh (e.symm ▸ hN)
        · exact fun wh => Finset.mem_compl.mp out (Finset.mem_union_left _ wh)
      · exact fun wh => Finset.disjoint_left.mp dis wh nw
    · intro notH
      by_cases nw : w ∈ A.N
      · exact Or.inr nw
      · left
        rw [cc]
        exact Finset.mem_insert_of_mem (Finset.mem_compl.mpr fun h =>
          (Finset.mem_union.mp h).elim notH nw)
  have n3 : A.N.card=3 := by
    rw [nread,Finset.card_insert_of_notMem hE,show E.card=2 by decide]
  have c5 : A.C.card=5 := by
    have join := Finset.card_union_add_card_inter A.C A.N
    rw [union,Finset.card_compl,ZMod.card,ha,cN,Finset.card_singleton,n3] at join
    omega
  have ysub : normalizedEndpoints ⊆ A.Zᶜ := by
    intro w wy
    apply Finset.mem_compl.mpr
    intro wz
    exact Finset.disjoint_left.mp disZ wz wy
  refine ⟨?_,?_,c5,n3,cN,?_,?_⟩
  · rw [Finset.card_compl,ZMod.card,hz]
  · rw [Finset.inter_eq_right.mpr ysub]
    decide
  · change (A.C ∪ A.N)ᶜ=A.H
    rw [union,compl_compl]
  · rw [nread]
    ext w
    constructor
    · intro ww
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ww
      exact (Finset.mem_insert.mp mem).resolve_left ne
    · intro mem
      exact Finset.mem_erase.mpr ⟨fun e => hE (e ▸ mem),Finset.mem_insert_of_mem mem⟩

/-- Every affine restoration of an exact nested integer seed is positive
in both orders at the supplied q. This uses no disjoint-row assumption,
modular zero, table-checker completeness, or conclusion on isolation. -/
theorem oneRepeatNested_restored_positive_of_integer_seed
    (q : C22ProjectiveRoot) (A : OneRepeatNormalizedChart) (inDomain : A ∈ nestedOneRepeatCharts)
    (integerSeed : A.nestedIntegerZero)
    (α β : Fin 2) (δ y c d : K) (hy : y≠0) (hd : d≠0) :
    (oneRepeatRestoredRow A.Z α δ y,oneRepeatRestoredColumn A.C A.N β c d)
      ∈ positiveSites q 8 8 ∧
    (oneRepeatRestoredColumn A.C A.N β c d,oneRepeatRestoredRow A.Z α δ y)
      ∈ positiveSites q 8 8 := by
  obtain ⟨hz,ha,exactBuckets⟩ :=
    (nestedIntegerZero_iff_circularIntegerZero inDomain).mp integerSeed
  obtain ⟨_,hOutside,avoid⟩ := nested_chart_cases inDomain
  have dZ : Disjoint A.Z ({-1,1} : Finset K) := by
    apply Finset.disjoint_left.mpr
    intro w wz wy
    obtain ⟨n0,n1⟩ := nested_chart_avoids_short inDomain w wz
    rcases Finset.mem_insert.mp wy with e | e
    · exact n0 e
    · exact n1 (Finset.mem_singleton.mp e)
  have dH : Disjoint A.H A.N := by
    apply Finset.disjoint_left.mpr
    intro w wh wn
    obtain ⟨n1,n10,nh⟩ := avoid w wh
    rw [OneRepeatNormalizedChart.N,normalizedEndpoints_read] at wn
    rcases Finset.mem_insert.mp wn with e | e
    · exact nh e
    · rcases Finset.mem_insert.mp e with e | e
      · exact n10 (e.trans (show (-1 : K)=10 by decide))
      · exact n1 (Finset.mem_singleton.mp e)
  obtain ⟨x6,overlap,c5,n3,share,hread,erase⟩ :=
    nested_structure A (Finset.mem_compl.mp hOutside) dZ dH hz ha
  let z := ascendingKeys A.Z hz
  let a := ascendingKeys A.H ha
  apply oneRepeat_restored_positive_of_seed_with_row_doubles q α β δ y c d hy hd
    A.Z A.C A.N A.H A.h z a x6 c5 n3 (.inr overlap) share hread erase
  intro w
  apply (circularBorder_det_zero_iff w A.h (-1) 1 (by decide) erase z a).mpr
  simpa only [show (10 : K)= -1 by decide] using exactBuckets

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
