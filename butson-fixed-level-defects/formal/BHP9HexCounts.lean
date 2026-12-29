module

public import BHP9HexBins
public import BHP9HexPlane

import BHP9HexRoot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

noncomputable section
namespace BHP9.Hexagon

/-- Integer sign restricted to one or minus one. -/
@[expose] def Sign (t : ℤ) : Prop := t = 1 ∨ t = -1

variable {I : Type} [Fintype I] {z : ℂ}

/-- Sum the signed observations assigned to a given residue class modulo six. -/
def bin (d : I → Fin 6) (s : I → ℤ) (k : Fin 6) : ℤ :=
  ∑ j, if d j = k then s j else 0

/-- Count the observations in each of the six residue classes. -/
def pop (d : I → Fin 6) : Fin 6 → ℤ := bin d (fun _ => 1)

theorem total (six : Fintype.card I = 6) (d : I → Fin 6) :
    pop d 0+pop d 1+pop d 2+pop d 3+pop d 4+pop d 5 = 6 := by
  rw [← Fin.sum_univ_six (pop d)]
  unfold pop bin
  rw [Finset.sum_comm]
  simp [six]

theorem occupied (d : I → Fin 6) (i : I) : pop d (d i) ≠ 0 := by
  let f (j : I) : ℤ := if d j = d i then 1 else 0
  have nn (j : I) (_ : j ∈ Finset.univ) : 0 ≤ f j := by unfold f; split <;> decide
  have h : f i ≤ ∑ j, f j := Finset.single_le_sum nn (Finset.mem_univ i)
  rw [show f i = 1 by simp [f]] at h
  change (∑ j, f j) ≠ 0
  omega

theorem bins (d : I → Fin 6) (s : I → ℤ) (hs : ∀ j, Sign (s j))
    (k : Fin 6) : Bin (pop d k) (bin d s k) := by
  let p (j : I) : ℤ := if s j = 1 then 1 else 0
  let m (j : I) : ℤ := if s j = -1 then 1 else 0
  refine ⟨bin d p k,bin d m k,?_,?_,?_,?_⟩
  · unfold bin
    apply Finset.sum_nonneg
    intro j _
    by_cases t : d j = k <;> by_cases e : s j = 1 <;> simp [p,t,e]
  · unfold bin
    apply Finset.sum_nonneg
    intro j _
    by_cases t : d j = k <;> by_cases e : s j = -1 <;> simp [m,t,e]
  · unfold pop bin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hs j with e|e <;> by_cases t : d j = k <;> norm_num [p,m,t,e]
  · unfold bin
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hs j with e|e <;> by_cases t : d j = k <;> norm_num [p,m,t,e]

theorem grouped (d : I → Fin 6) (s : I → ℤ) (x : ℂ) :
    poly6 (bin d s) x = ∑ j, (s j:ℂ)*x^(d j).val := by
  have h : poly6 (bin d s) x = ∑ k : Fin 6, (bin d s k : ℂ) * x^k.val := by
    rw [Fin.sum_univ_six]
    norm_num [poly6]
  rw [h]
  simp only [bin,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ k : Fin 6, if d j = k then (s j : ℂ)*x^k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases e : d j = k <;> simp [e]
    _ = _ := by simp

theorem digit (hz : IsPrimitiveRoot z 12) (x : ℂ) (hx : x^12=1) :
    ∃ k : Fin 6, ∃ e : ℤ, Sign e ∧ x = (e:ℂ)*z^k.val := by
  obtain ⟨n,hn,he⟩ := hz.eq_pow_of_pow_eq_one hx
  by_cases h : n < 6
  · refine ⟨⟨n,h⟩,1,Or.inl rfl,?_⟩
    simpa using he.symm
  · refine ⟨⟨n-6,by omega⟩,-1,Or.inr rfl,?_⟩
    calc
      x = z^(6+(n-6)) := by rw [show 6+(n-6)=n by omega,he]
      _ = _ := by rw [pow_add,antipode hz]; simp

theorem read_score (hz : IsPrimitiveRoot z 12)
    (r : I → ℂ) (d : I → Fin 6) (s : I → ℤ)
    (hs : ∀ j, Sign (s j)) (read : ∀ j, r j = (s j:ℂ)*z^(d j).val) :
    Complex.normSq (∑ j, (r j)^2) =
      (score (pop d 0) (pop d 1) (pop d 2) (pop d 3) (pop d 4) (pop d 5) : ℝ) := by
  rw [← measured hz (pop d)]
  apply congrArg Complex.normSq
  unfold pop
  rw [grouped]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [read,mul_pow,← pow_mul,Nat.mul_comm (d j).val 2,pow_mul]
  rcases hs j with e|e <;> simp [e]

end BHP9.Hexagon
