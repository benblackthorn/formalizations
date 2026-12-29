module

public import Cyc22ReverseMirrorTriple

/-! A nonzero three-point weight in the same unnormalized complex convention. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Two pulses at four and minus four with a compensating value at zero. -/
@[expose] noncomputable def beam (q : C22ProjectiveRoot) (k : F) : Signal := fun e =>
  (if e = 4 then 1 else 0) + (if e = -4 then 1 else 0) -
    (if e = 0 then echo q k 4 else 0)

theorem beam_live (q : C22ProjectiveRoot) (k : F) : beam q k ≠ 0 := by
  intro hz
  have h := congrFun hz 4
  simp [beam,show (4 : F) ≠ -4 by decide,show (4 : F) ≠ 0 by decide] at h

theorem beam_support (q : C22ProjectiveRoot) (k : F) : Within visible (beam q k) := by
  intro x hx
  by_contra hn
  have h₀ : x ≠ 0 := by rintro rfl; exact hn (by simp [visible])
  have h₁ : x ≠ 4 := by rintro rfl; exact hn (by simp [visible])
  have h₂ : x ≠ -4 := by rintro rfl; exact hn (by simp [visible])
  exact hx (by simp [beam,h₀,h₁,h₂])

theorem beam_price (q : C22ProjectiveRoot) (k : F) (f : Signal) :
    price (beam q k) f = f 4 + f (-4) - echo q k 4*f 0 := by
  simp [price,beam,sub_mul,add_mul,ite_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem kernel_reflect (q : C22ProjectiveRoot) (k x : F) :
    kernelY q k rowFour (-x) = kernelY q k rowFour x := by
  rw [echoes,echoes,mul_neg,mul_neg,echo_neg,echo_neg]

theorem kernel_relation (q : C22ProjectiveRoot) (k : F) :
    kernelY q k rowFour 3 + kernelY q k rowFour 5 =
      echo q k 4 * kernelY q k rowFour 1 := by
  rw [echoes,echoes,echoes,mul_one,mul_one,mul_add,echo_mul,echo_mul]
  rw [show (2:F)*3=4+2 by decide, show (3:F)*3=-(4-2) by decide,
    show (2:F)*5=-(4-3) by decide, show (3:F)*5=-(4+3) by decide]
  simp only [echo_neg]
  ring

theorem beam_residue (q : C22ProjectiveRoot) (k t : F) (ht : t ∈ tips) :
    price (beam q k) (restCol q k rowFour t) = 0 := by
  rw [beam_price]
  have h₀ : (0 : F) ≠ t := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · decide
    rw [Finset.mem_singleton.mp h]; decide
  have h₁ : (4 : F) ≠ t := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · decide
    rw [Finset.mem_singleton.mp h]; decide
  have h₂ : (-4 : F) ≠ t := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · decide
    rw [Finset.mem_singleton.mp h]; decide
  simp only [restCol,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₀,mul_zero,sub_zero]
  rcases Finset.mem_insert.mp ht with rfl | h
  · rw [show (1:F)-4= -3 by ring,show (1:F)-(-4)=5 by ring,kernel_reflect,
      kernel_relation,sub_self]
  rw [Finset.mem_singleton.mp h,show (-1:F)-4= -5 by ring,
    show (-1:F)-(-4)=3 by ring,kernel_reflect,kernel_reflect,add_comm,kernel_relation,sub_self]

theorem beam_weight (q : C22ProjectiveRoot) (k : F) :
    Weight q k visible rowFour tips (beam q k) := by
  refine ⟨beam_live q k,beam_support q k,?_,?_,beam_residue q k⟩
  · rw [beam_price,phase_zero,mul_one,echo,sub_self]
  rw [beam_price,neg_neg,neg_zero,phase_zero,mul_one,echo,add_comm,sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
