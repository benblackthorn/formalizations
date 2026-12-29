module

public import Cyc22BalancedShiftSeed
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A rational coordinate cleared on an arbitrary finite list
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem hit (x : ℂ) (hx : x ≠ 0) :
    ∃ l : ℂ →ₗ[ℚ] ℚ, l x ≠ 0 := by
  classical
  let B := Module.Free.chooseBasis ℚ ℂ
  have hn : B.repr x ≠ 0 := fun e => hx (B.repr.injective (by rw [e, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra hall
    apply hn
    apply Finsupp.ext
    intro i
    exact Classical.byContradiction fun h => hall ⟨i, h⟩
  exact ⟨B.coord i, hi⟩

private theorem common_multiple (r : F × F → ℚ) (S : Finset (F × F)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ S, ∃ a : ℤ, (a : ℚ) = n * r i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨n,hn,h⟩ := ih
    have hd : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_nz
    have he : ((r i).num : ℚ) = r i * (r i).den :=
      ((eq_div_iff hd).mp (Rat.num_div_den (r i)).symm).symm
    refine ⟨n * (r i).den, mul_ne_zero hn (r i).den_nz, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      refine ⟨(n : ℤ) * (r i).num, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, he]
      ring
    · obtain ⟨a,ha⟩ := h j hj
      refine ⟨((r i).den : ℤ) * a, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ha]
      ring

/-- Only a finite list of values needs an integral coordinate, not the
whole complex vector space. -/
theorem coordinate (g : F × F → ℂ) (j : F × F) (h : g j ≠ 0) :
    ∃ (l : ℂ →ₗ[ℚ] ℚ) (u : F × F → ℤ),
      l (g j) ≠ 0 ∧ ∀ i, (u i : ℚ) = l (g i) := by
  classical
  obtain ⟨l,hl⟩ := hit (g j) h
  obtain ⟨n,hn,h⟩ := common_multiple (fun i => l (g i)) Finset.univ
  choose u hu using (fun i => h i (Finset.mem_univ i))
  refine ⟨(n : ℚ) • l, u, ?_, ?_⟩
  · change (n : ℚ) * l (g j) ≠ 0
    exact mul_ne_zero (by exact_mod_cast hn) hl
  · exact hu

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
