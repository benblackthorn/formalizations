module

public import Cyc22PaleyBandEightTieChambers
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

variable {K H N : Keys} {y z e f u v u' v' : F}

theorem extract_marks (d : Tableau K H N) (s : SignPair H N z e) :
    ∃ u v : F, Opposed u v ∧ H = move z (holes u v) ∧ N = move z (removeFifth v) := by
  have ht : Tableau K (move (-z) H) (move (-z) N) := by
    exact ⟨d.four,d.nz,by rw [move_card,d.three],by rw [move_card,d.minus],
      move_apart d.apart⟩
  have hw := s.transport (-z)
  rw [neg_add_cancel] at hw
  obtain ⟨x,y,hd,hh,hn⟩ := extract_base ht hw
  exact ⟨x,y,hd,by rw [← hh,moved_back],by rw [← hn,moved_back]⟩

private theorem power_bound {u v : F} :
    (C u*(X-C v)^5).natDegree ≤ 5 := by
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_pow,natDegree_X_sub_C])

theorem center_unique (h : H.card = 3) (s : SignPair H N y e) (t : SignPair H N z f) :
    y = z := by
  have hd : marker Hᶜ ∣ C f*(X-C y)^5 - C e*(X-C z)^5 := by
    apply marker_divides
    intro x hx
    simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C]
    by_cases hn : x ∈ N
    · rw [s.2.2.2 _ hn,t.2.2.2 _ hn]
      ring
    have hp : x ∈ (H ∪ N)ᶜ :=
      Finset.mem_compl.mpr fun h => (Finset.mem_union.mp h).elim (Finset.mem_compl.mp hx) hn
    rw [s.2.2.1 _ hp,t.2.2.1 _ hp]
    ring
  have he : C f*(X-C y)^5 - C e*(X-C z)^5 = 0 := by
    by_contra hn
    obtain ⟨L,hL⟩ := hd
    have hv : L ≠ 0 := fun h₀ => hn (by rw [hL,h₀,mul_zero])
    have hu : (C f*(X-C y)^5-C e*(X-C z)^5).natDegree ≤ 5 :=
      (natDegree_sub_le _ _).trans (max_le power_bound power_bound)
    rw [hL,natDegree_mul (marker_live _) hv,marker_card,key_compl,h] at hu
    omega
  have hm := congrArg (fun A : F[X] => A.eval y) he
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_zero,sub_self,
    zero_pow (by decide : 5 ≠ 0),mul_zero,zero_sub,neg_eq_zero] at hm
  by_contra hne
  exact mul_ne_zero (sign_ne s.2.1).1 (pow_ne_zero 5 (sub_ne_zero.mpr hne)) hm

theorem recover_marks (d : Opposed u v) (t : Opposed u' v')
    (hh : move y (holes u v) = move z (holes u' v'))
    (hn : move y (removeFifth v) = move z (removeFifth v')) :
    y = z ∧ u = u' ∧ v = v' := by
  have hs := d.sign y
  rw [hh,hn] at hs
  have hy := center_unique (by rw [move_card,t.hole_size]) hs (t.sign z)
  subst z
  have hv := gap_inj d.neg t.neg (move_inj hn)
  subst v'
  have he := d.hole_sum
  rw [move_inj hh,t.hole_sum] at he
  exact ⟨rfl,add_right_cancel he.symm,rfl⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
