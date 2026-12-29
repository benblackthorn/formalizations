module

import Cyc22ReverseMirrorHoles
public import Cyc22ReverseMirrorBranch
public import Cyc22ReversePaleyOrient

/-! OriginalPattern splits into disjoint symmetric and directed Paley alternatives. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open CentralFold.QuadJets.Seven.Low renaming total → sumKeys

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem paley_case {U : Shore} (h : OriginalPattern U) : symmetricRows U ∨ paleyRows U := by
  obtain ⟨s,t,a,b,hr,hb,z,hp,_,_⟩ := h
  rcases hp with h0 | h0 | h0
  · left
    refine ⟨s,t,a,b,hr,hb,z,?_⟩
    apply h0.trans
    ext e
    simp only [rowFour,Finset.mem_insert,Finset.mem_singleton]
  · right
    refine ⟨s,t,a,-b,hr,neg_ne_zero.mpr hb,?_,?_⟩
    · rw [refl_pull,refl_pull]
      exact reflected_layout z
    rw [refl_pull,h0,refl_short]
  exact Or.inr ⟨s,t,a,b,hr,hb,z,h0⟩

theorem no_reflection : reflSet short ≠ short := by
  have hn : sumKeys short = -6 := by
    have a : (5:F) ∉ ({-5,-2,-4} : Keys) := by decide
    have b : (-5:F) ∉ ({-2,-4} : Keys) := by decide
    have c : (-2:F) ∉ ({-4} : Keys) := by decide
    rw [sumKeys,short,Finset.sum_insert a,Finset.sum_insert b,Finset.sum_insert c,
      Finset.sum_singleton]
    ring
  have he : sumKeys (reflSet short) = -sumKeys short := by
    have hi : Function.Injective (fun x : F => -x) := fun _ _ h => neg_inj.mp h
    rw [sumKeys,sumKeys,reflSet,Finset.sum_image hi.injOn,Finset.sum_neg_distrib]
  intro h
  rw [h,hn] at he
  exact (by decide : (-6:F) ≠ -(-6)) he

theorem not_symmetric {U : Shore} (h : paleyRows U) : ¬ symmetricRows U := by
  obtain ⟨s,t,a,b,hr,hb,z,hy⟩ := h
  rintro ⟨i,j,c,d,hi,hd,g,hw⟩
  obtain ⟨h1,h2⟩ := same_slots hr hi hb hd z g
  subst i j
  let H := (keys U s ∪ keys U t)ᶜ
  have he : Mirror.stencil H rowFour = keys U t := by
    apply pull_injective c hd
    exact (pull_stencil hd (holes g) four_reflect).trans hw.symm
  have hf : rowFour = short := by
    have hj := pull_stencil hb (holes z) four_reflect
    rw [← hy,← he]
    exact hj.symm
  apply no_reflection
  rw [← hf]
  apply Finset.eq_of_subset_of_card_le
  · intro e he'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he'
    exact four_reflect u hu
  rw [refl_card]

theorem paley_no_double {U : Shore} (h : paleyRows U) :
    U.card = 9 ∧ majority U = 5 ∧ doubles U = 0 := by
  obtain ⟨_,_,_,_,hr,hb,z,_⟩ := h
  exact row_sizes hr hb z

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
