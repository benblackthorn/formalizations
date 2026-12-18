module

public import ConductorDescent.Interval.Small.Eleven.Inequality

/-!
# Five entries suffice for every integral test
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]
variable {e : Word D}


theorem opposite_sum (r s : Fin D → ℤ) (d : Fin D) :
    innerSum r s (-d) = innerSum s r d := by
  rw [innerSum,innerSum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (-d))]
  simp only [Equiv.coe_addRight,neg_add_cancel_right,mul_comm]

theorem reverse_kernel (C : Grid D) (x : Fin 11) (d : Fin D) :
    kernel C (-x) (-d) = kernel C x d := by
  rw [kernel,kernel]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (-x))]
  simp only [opposite_sum,Equiv.coe_addRight,neg_add_cancel_right]

theorem reverse_sample (C : Grid D) (x : Fin 11) (b : Fin D) (o : Option (Fin D)) :
    sample C (-x) b (o.map (-·)) = sample C x b o := by
  cases o with
  | none => rfl
  | some d => simp only [Option.map_some,sample,neg_mul,reverse_kernel]

theorem only_five (f : Fin 11 → ℤ) (z : f 0 = 0) (sym : ∀ t, f (-t) = f t) :
    ∑ t, f t = 2 * (f 1 + f 2 + f 3 + f 4 + f 5) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f (-5) + (f (-4) +
    (f (-3) + (f (-2) + (f (-1) + 0)))))))))) = _
  rw [z,sym,sym,sym,sym,sym]
  ring

theorem half_score (C : Grid D) (sy : Symmetric e) (b : Fin D) (a : Fin 11) :
    score C e b a = 2 * (sample C a b (e 1) + sample C (a*2) b (e 2) +
      sample C (a*3) b (e 3) + sample C (a*4) b (e 4) + sample C (a*5) b (e 5)) := by
  have z : sample C (a*0) b (e 0) = 0 := by rw [sy.1]; rfl
  have sym (x : Fin 11) : sample C (a*(-x)) b (e (-x)) = sample C (a*x) b (e x) :=
    by rw [mul_neg,sy.2,reverse_sample]
  simpa only [score,mul_one] using only_five (fun x => sample C (a*x) b (e x)) z sym

omit [NeZero D] in
theorem Symmetric.empty (sy : Symmetric e)
    (h1 : e 1 = none) (h2 : e 2 = none) (h3 : e 3 = none) (h4 : e 4 = none)
    (h5 : e 5 = none) : ∀ i, e i = none := by
  have all : ∀ i : Fin 11, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = -1 ∨ i = -2 ∨ i = -3 ∨ i = -4 ∨ i = -5 := by decide
  intro i
  rcases all i with h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  all_goals simp only [sy.1,sy.2,h1,h2,h3,h4,h5,Option.map_none]

end ConductorDescent.Interval.Small.ElevenSites
