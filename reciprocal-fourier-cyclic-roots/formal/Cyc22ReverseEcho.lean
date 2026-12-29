module

public import Cyc22ReverseQuotient

/-! Symmetric minority. The four summands are the original normalized row labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Four residues two and three together with their negatives. -/
abbrev rowFour : Keys := {2,-2,3,-3}

/-- Sum of the phases for two opposite arguments. -/
noncomputable abbrev echo (q : C22ProjectiveRoot) (k u : F) : ℂ :=
  phase q k u + phase q k (-u)

theorem echo_zero (q : C22ProjectiveRoot) (k : F) : echo q k 0 = 2 := by
  simp only [echo,neg_zero,phase_zero]
  ring

theorem echo_neg (q : C22ProjectiveRoot) (k u : F) : echo q k (-u) = echo q k u := by
  simp only [echo,neg_neg,add_comm]

theorem echo_mul (q : C22ProjectiveRoot) (k u v : F) :
    echo q k u * echo q k v = echo q k (u+v) + echo q k (u-v) := by
  simp only [echo,add_mul,mul_add,phase_mul]
  rw [show -u + -v = -(u+v) by ring, show -u + v = -(u-v) by ring,sub_eq_add_neg]
  ring

theorem echo_two (q : C22ProjectiveRoot) (k u : F) :
    echo q k (2*u) = echo q k u ^ 2 - 2 := by
  rw [two_mul,sq,echo_mul,sub_self,echo_zero,add_sub_cancel_right]

theorem echo_three (q : C22ProjectiveRoot) (k u : F) :
    echo q k (3*u) = echo q k u ^ 3 - 3*echo q k u := by
  have h := echo_mul q k (2*u) u
  rw [echo_two,show 2*u+u=3*u by ring,show 2*u-u=u by ring] at h
  calc
    _ = (echo q k u ^ 2 - 2)*echo q k u - echo q k u := by rw [h,add_sub_cancel_right]
    _ = _ := by ring

theorem echoes (q : C22ProjectiveRoot) (k u : F) :
    kernelY q k rowFour u = echo q k (2*u) + echo q k (3*u) := by
  have ha : (2 : F) ∉ ({-2,3,-3} : Keys) := by decide
  have hb : (-2 : F) ∉ ({3,-3} : Keys) := by decide
  have hc : (3 : F) ∉ ({-3} : Keys) := by decide
  rw [kernelY,rowFour,Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_insert hc,
    Finset.sum_singleton]
  simp only [echo,mul_comm u,add_assoc,neg_mul]

theorem echoes_edit (q : C22ProjectiveRoot) (k u : F) :
    kernelY q k rowFour u - 2*echo q k u =
      (echo q k u - 2)^2 * (echo q k u + 5) + 11*(echo q k u - 2) := by
  rw [echoes,echo_two,echo_three]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
