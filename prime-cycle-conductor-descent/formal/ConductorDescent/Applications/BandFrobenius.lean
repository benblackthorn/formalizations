module

public import ConductorDescent.Applications.BandOrbit

/-!
# A finite field containing the common root

Two applications of the seventh Frobenius power fix every
time character. The bound on the orbit of a common root
therefore bounds its degree over the time field.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}
variable [CharP K 5]

private noncomputable def twice (K : Type*) [Field K] [CharP K 5] : K →+* K :=
  (Progression.bar K).comp (Progression.bar K)

private theorem fixed (hω : IsPrimitiveRoot ω 29) (j : ZMod 29) (U : Heights) (a : ℤ) :
    (rowPoly ω j U a).map (twice K) = rowPoly ω j U a := by
  rw [rowPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, twice, RingHom.comp_apply,
    conjugate hω, conjugate hω, neg_neg]

private theorem iterate (x : K) (n : ℕ) :
    (twice K)^[n] x = x ^ (5 ^ (14 * n) : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change ((x ^ (5 ^ (14 * n) : ℕ)) ^ (5 ^ 7 : ℕ)) ^ (5 ^ 7 : ℕ) = _
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show 14 * n + 7 + 7 = 14 * n.succ by omega]

theorem bounded_root [IsAlgClosed K] (hω : IsPrimitiveRoot ω 29)
    (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : (∃ i, a < U i ∧ U i < a + w) ∨ (∃ i, b < V i ∧ V i < b + w)) :
    ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧ ∃ x : K,
      Shared (rowPoly ω j U a) (rowPoly ω j V b) x ∧
      ∃ n : ℕ, 0 < n ∧ n + 2 ≤ w ∧ x ^ (5 ^ (14 * n) : ℕ) = x := by
  obtain ⟨j, hj, D, hd, x, hx, hs⟩ := nonunitary hω h g hc hi
  have hn : x ≠ 1 := by
    intro he
    exact hs.outside (by rw [he, map_one, one_mul])
  obtain ⟨n, hn, hw, he⟩ := hd.period (twice K) (fixed hω _ _ _) (fixed hω _ _ _) hx hn
  exact ⟨j, hj, x, hs, n, hn, hw, (iterate x n).symm.trans he⟩

end ConductorDescent.HeightFactors
