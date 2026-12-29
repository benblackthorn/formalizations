module

public import Cyc22ReverseOverlapRoots
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Append the variable as the last row, with factors x−z and the original order on H. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem det_three (v : Fin 3 → F) :
    (Matrix.vandermonde v).det = (v 1-v 0)*(v 2-v 0)*(v 2-v 1) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1,2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  simp only [Finset.prod_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide),
    Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem det_four (v : Fin 4 → F) :
    (Matrix.vandermonde v).det = ((v 1-v 0)*(v 2-v 0)*(v 2-v 1)) *
      ((v 3-v 0)*(v 3-v 1)*(v 3-v 2)) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1,2,3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2,3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide]
  simp only [Finset.prod_insert (show (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4)) by decide),
    Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide),
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

variable {H : Keys}

private theorem read_product (h : Order H 3) (x : F) :
    (∏ i : Fin 3, (x - key h i)) = ∏ z ∈ H, (x-z) := by
  refine Finset.prod_bij (fun i _ => key h i) (fun i _ => (h i).property) ?_ ?_ ?_
  · intro i _ j _ he
    exact h.injective (Subtype.ext he)
  · intro z hz
    obtain ⟨i,hi⟩ := h.surjective ⟨z,hz⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  · intro i _
    rfl

private theorem read_sum (h : Order H 3) :
    (∑ z ∈ H, z) = key h 0 + key h 1 + key h 2 := by
  have hs := key_sum h (fun z => z)
  rw [Fin.sum_univ_three] at hs
  exact hs.symm

theorem appended_det (h : Order H 3) (x : F) :
    (Matrix.vandermonde (append (key h) x)).det =
      (Matrix.vandermonde (key h)).det * ∏ z ∈ H, (x-z) := by
  calc
    _ = ((key h 1-key h 0)*(key h 2-key h 0)*(key h 2-key h 1)) *
        ((x-key h 0)*(x-key h 1)*(x-key h 2)) := det_four (append (key h) x)
    _ = _ := by rw [det_three, ← read_product h x, Fin.prod_univ_three]

theorem appended_first (h : Order H 3) (x : F) :
    firstE (append (key h) x) = (∑ z ∈ H, z) + x := by
  rw [read_sum h]
  change key h 0 + (key h 1 + (key h 2 + x)) = _
  ring

theorem appended_second (h : Order H 3) (x : F) :
    secondE (append (key h) x) = secondE (append (key h) 0) + (∑ z ∈ H, z)*x := by
  rw [read_sum h]
  let u := key h 0 * key h 1 + key h 0 * key h 2 + key h 1 * key h 2
  let s := key h 0 + key h 1 + key h 2
  change u + s*x = u + s*0 + s*x
  rw [mul_zero,add_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
