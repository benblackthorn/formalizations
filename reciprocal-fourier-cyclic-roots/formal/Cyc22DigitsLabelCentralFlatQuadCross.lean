module

public import Cyc22DigitsLabelCentralFlatQuadRead

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

open C22Digits.Center (sign_neg)

/-- Pair the signed grid with a second coefficient word in
the order in which those four sites occur. -/
abbrev crossed (y t : Quartet) (z w : Four ℂ) : ℂ :=
  row4 y z t.1 * w.1 + act (fun i => row4 y z (t.2 i)) w.2

theorem sign_swap (a b : F) : sign (b-a) = -sign (a-b) := by
  rw [← neg_sub a b,sign_neg]

theorem crossed_swap (y t : Quartet) (z w : Four ℂ) :
    crossed t y w z = -crossed y t z w := by
  have h (x : F) : row4 t w x =
      -(sign (x-t.1)*w.1 + act (fun i => sign (x-t.2 i)) w.2) := by
    simp only [row4,point,act,sign_swap x t.1,sign_swap x (t.2 0),
      sign_swap x (t.2 1),sign_swap x (t.2 2)]
    ring
  simp only [crossed,h]
  simp only [row4,point,act]
  ring

theorem crossed_hit (p : Quiet4 q d y (positions t) z) (w : Four ℂ) :
    scale q (tone d) * crossed y t z w = total4 z * total4 w := by
  have hh := sub_eq_zero.mp (p.off t.1 (Finset.mem_insert_self _ _))
  have ht (i : Fin 3) := sub_eq_zero.mp (p.off (t.2 i)
    (Finset.mem_insert_of_mem (in_sites _ i)))
  simp only [crossed,act,mul_add,← mul_assoc,hh,ht]
  simp only [total4,act,ones]
  ring

/-- No field automorphism and no free choice of a second root:
the paired equations have the same scale and opposite transpose. -/
theorem paired_zero {w : Four ℂ} (p : Quiet4 q d y (positions t) z)
    (p' : Quiet4 q d t (positions y) w) :
    total4 z = 0 ∨ total4 w = 0 := by
  have he := crossed_hit p' z
  rw [crossed_swap,mul_neg,crossed_hit p,mul_comm (total4 w)] at he
  have hf : (2 : ℂ)*(total4 z * total4 w) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left two_ne_zero)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
