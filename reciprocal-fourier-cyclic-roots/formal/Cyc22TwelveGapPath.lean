module

public import Cyc22TwelveGapSigns
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Gap
open Polynomial

/-- Ordering of the three omitted residues with two successive square differences. -/
structure Path (R : Finset K) where
  /-- Initial omitted residue on the two-step path. -/
  a : K
  /-- Middle omitted residue on the two-step path. -/
  b : K
  /-- Final omitted residue on the two-step path. -/
  c : K
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  cut : Rᶜ = {a,b,c}
  first : (eta a).eval b = 1
  second : (eta b).eval c = 1

theorem reverse_edge {u v : K} (h : (eta u).eval v = -1) : (eta v).eval u = 1 := by
  rw [eta_skew, h, neg_neg]

theorem extend_edge {R : Finset K} {a b c : K}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (cut : Rᶜ = {a,b,c})
    (e : (eta a).eval b = 1) : Nonempty (Path R) := by
  rcases eta_pm bc.symm with h | h
  · exact ⟨⟨a,b,c,ab,ac,bc,cut,e,h⟩⟩
  rcases eta_pm ac.symm with k | k
  · refine ⟨⟨a,c,b,ac,ab,bc.symm,?_,k,reverse_edge h⟩⟩
    rw [cut]
    ext i
    simp [or_comm]
  · refine ⟨⟨c,a,b,ac.symm,bc.symm,ab,?_,reverse_edge k,e⟩⟩
    rw [cut]
    ext i
    simp [or_left_comm, or_comm]

theorem path_exists {R : Finset K} (hR : R.card = 8) : Nonempty (Path R) := by
  have h : (Rᶜ).card = 3 := by
    rw [Finset.card_compl,hR,show Fintype.card K = 11 by simp [K,ZMod.card]]
  obtain ⟨a,b,c,ab,ac,bc,cut⟩ := Finset.card_eq_three.mp h
  rcases eta_pm ab.symm with e | e
  · exact extend_edge ab ac bc cut e
  · refine extend_edge ab.symm bc ac ?_ (reverse_edge e)
    rw [cut]
    ext i
    simp [or_left_comm]

namespace Path
variable {R : Finset K} (g : Path R)

theorem out_a : g.a ∉ R := Finset.mem_compl.mp (by rw [g.cut]; simp)
theorem out_b : g.b ∉ R := Finset.mem_compl.mp (by rw [g.cut]; simp)
theorem out_c : g.c ∉ R := Finset.mem_compl.mp (by rw [g.cut]; simp)

/-- Fifth power of the displacement between path endpoints. -/
@[expose] def bend : K := (eta g.a).eval g.c

theorem bend_pm : pm g.bend := eta_pm g.ac.symm

theorem split (f : K → K) :
    (∑ x ∈ R, f x) + (f g.a + (f g.b + f g.c)) = ∑ x, f x := by
  have h := Finset.sum_add_sum_compl R f
  rw [g.cut, Finset.sum_insert (by simp [g.ab, g.ac]),
    Finset.sum_insert (by simp [g.bc]), Finset.sum_singleton] at h
  exact h

theorem short {P : K[X]} (h : P.natDegree ≤ 5) :
    (∑ x ∈ R, P.eval x) = -(P.eval g.a + (P.eval g.b + P.eval g.c)) := by
  apply eq_neg_iff_add_eq_zero.mpr
  exact (g.split (fun x => P.eval x)).trans (sum5 h)

end Path

end Gap

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
