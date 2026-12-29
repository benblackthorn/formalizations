module

public import Cyc22DigitsLabelCentralFlatQuadProjection
import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Wave differences between each triple site and the distinguished site. -/
abbrev stepRow (q : C22ProjectiveRoot) (y : Quartet) (s : F) : Vec ℂ :=
  fun i => capWave q (s*y.2 i)-capWave q (s*y.1)

theorem step_eval (q : C22ProjectiveRoot) (y : Quartet) (s : F) (hz : total4 z = 0) :
    act (stepRow q y s) z.2 = wave4 q y z s := by
  have he : z.1 = -act ones z.2 := eq_neg_of_add_eq_zero_left hz
  rw [wave4,he]
  simp only [stepRow,wave,act,ones]
  ring

theorem zero_lift (hl : mass4 l = 0) : total4 (lift4 l) = 0 := by
  have he : total4 (lift4 l) = (mass4 l : ℂ) := by
    simp only [total4,embed3,ones,mass4,zOnes,act,Int.cast_add,Int.cast_mul,Int.cast_one]
  rw [he,hl,Int.cast_zero]

theorem omit_pair (w : Border q u v N y t A B) (hl : mass4 l = 0) :
    (∑ s : F, dye N s * ft q B s * evaluate4 q t l (v-s)) = 0 := by
  have he (s : F) : dye N s * ft q B s * evaluate4 q t l (v-s) =
      -(ft q A s * evaluate4 q t l (v-s)) := by
    by_cases hs : s = v
    · have hz : evaluate4 q t l (v-v) = 0 :=
        (train_center4 q v t (lift4 l)).trans (zero_lift hl)
      rw [hs,hz,mul_zero,mul_zero,neg_zero]
    rw [projected_pair w s hs,neg_mul]
  have ho (x : F) (hx : x ∈ positions t) :
      (∑ s : F, ft q A s * capWave q ((v-s)*x)) = 0 :=
    omit_tone q A v x (not_ne_iff.mp fun hn => Finset.mem_compl.mp (w.left x hn) hx)
  have ha := ho _ (Finset.mem_insert_self _ _)
  have hb (i : Fin 3) := ho _ (Finset.mem_insert_of_mem (in_sites t.2 i))
  simp only [he,Finset.sum_neg_distrib]
  simp only [evaluate4,wave4,act,wave,mul_add,← mul_assoc,
    Finset.sum_add_distrib,← Finset.sum_mul,ha,hb,zero_mul,zero_add,neg_zero]

/-- Signed blend of quartet evaluations at shifted frequencies. -/
abbrev probe (q : C22ProjectiveRoot) (u v : F) (N : Keys) (y t : Quartet)
    (l : Four ℤ) : Vec ℂ :=
  blend (fun s => dye N s * evaluate4 q t l (v-s)) fun s => stepRow q y (s-u)

theorem zero_probe (hy : Separated y) (hn : Marks u v N) (w : Border q u v N y t A B)
    (hl : mass4 l = 0) :
    act (probe q u v N y t l) (placed4 q u y B).2 = 0 := by
  have he := projected_sum hy hn w
  rw [probe,blend_action]
  refine (Finset.sum_congr rfl ?_).trans (omit_pair w hl)
  intro s _
  rw [step_eval q y (s-u) he]
  have hf : wave4 q y (placed4 q u y B) (s-u) = ft q B s :=
    congrFun (placed4_train q u hy w.right) s
  rw [hf]
  ring

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
