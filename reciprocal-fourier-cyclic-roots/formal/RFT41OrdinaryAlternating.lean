module

public import RFT41OrdinaryRank

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem betti_union (m : Connection s t) (hs : Tame s) (ht : Tame t)
    (hi : Tame (s ∩ t : Set A)) (q : ℕ) :
    betti (s ∪ t : Set A) q =
      betti s q + betti t q - betti (s ∩ t : Set A) q +
        incoming s t (q + 1) + incoming s t q := by
  rw [← middle_rank s t m hs ht hi q]
  cases q with
  | zero =>
    rw [LinearMap.range_eq_top.mpr m.last, finrank_top]
    exact (add_zero _).symm
  | succ q =>
    let := finite_union_homology s t m hs ht hi (q + 1)
    have h := LinearMap.finrank_range_add_finrank_ker (m.back q)
    rw [m.overlap q, m.whole q, add_comm] at h
    change (finrank ℚ (groupQ (s ∪ t : Set A) (q + 1)) : ℤ) =
      (finrank ℚ (LinearMap.range (mergeQ s t (q + 1))) : ℤ) +
        (finrank ℚ (LinearMap.ker (wedgeQ s t q)) : ℤ)
    exact_mod_cast h.symm

theorem incoming_zero (q : ℕ) (h : Subsingleton (groupQ (s ∩ t : Set A) q)) :
    incoming s t (q + 1) = 0 := by
  let := h
  change (finrank ℚ (LinearMap.ker (wedgeQ s t q)) : ℤ) = 0
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

theorem betti_zero (X : Type u) [TopologicalSpace X] (q : ℕ)
    (h : Subsingleton (groupQ X q)) : betti X q = 0 := by
  let := h
  rw [betti, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The incoming and outgoing connecting ranks cancel, including at zero. -/
theorem shifted_alternation (f : ℕ → ℤ) (m : ℕ) :
    (∑ q ∈ Finset.range m, (-1 : ℤ) ^ q * (f (q + 1) + f q)) =
      f 0 - (-1 : ℤ) ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
