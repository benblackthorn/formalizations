module

public import Cyc22IntegralRecurrence

/-! All four orders on both ordered fibres, with the small linear coefficient flattened. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial AdjFold.EvenCenter

/-- Evaluation using the first n coefficients of a sequence. -/
@[expose] def view (c : ℕ → F) (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range n, c k * z ^ k

theorem face_view {U : Keys} (u : IntegralDual U) (a : Weights) (z : F)
    {j n : ℕ} (hn : n ≤ 10) (hi : U.card + j ≤ n + 1) :
    (face u a j).eval z = view (digits u a j) n z := by
  have he : (face u a j).eval z = view (digits u a j) 10 z := by
    change (evalRingHom z) (face u a j) = _
    conv_lhs => rw [face, map_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [map_mul, map_pow]
    change eval z (C _) * eval z X ^ k = _
    rw [eval_C, eval_X, digits, face_coeff, ite_eq_left (Finset.mem_range.mp hk)]
  rw [he]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro k _ he
  have e : n ≤ k := le_of_not_gt (fun h => he (Finset.mem_range.mpr h))
  rw [digits, face_far u a (by omega : U.card + j ≤ k + 1), zero_mul]

/-- Normalized digit frames satisfying signed evaluation equations through level four. -/
structure Frames (Q : Quad) (f g : Digits) : Prop where
  top : f 0 4 = 1
  flat : g 0 1 ≠ 0 → ∀ j : ℕ, 0 < j → j ≤ 4 → g j 1 = 0
  both : ∀ j : ℕ, j ≤ 4 → ∀ s, view (f j) (5 + j) (Q.site s) +
    (sign s : F) * view (g j) (2 + j) (Q.site s) = 0

/-- Layout and frame constraints recorded together for a pair of masks. -/
structure Recorded (p : Masks) (U V : Keys) (Q : Quad) (d : F) (f g : Digits) : Prop where
  layout : Layout p U V Q d
  frames : Frames Q f g
  large : ∀ H u v w A B : F, (∀ x ∈ U, x ^ 6 = H * x ^ 5 - u * x ^ 4 +
    v * x ^ 3 - w * x ^ 2 + A * x - B) → LargeLaw f H u v w A B
  small : ∀ L E J : F, (∀ x ∈ V, x ^ 3 = L * x ^ 2 - E * x + J) → SmallLaw g L E J

theorem physical_record (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ U V Q d f g, Recorded p U V Q d f g := by
  obtain ⟨U, V, Q, d, u, v, a₀, b₀, l, h⟩ := physical_series q hp
  obtain ⟨a, b, r⟩ := flat_gauge h
  have hu := l.large
  have hv := l.small
  refine ⟨U, V, Q, d, digits u a, digits v b, l, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [digits, face_low u a (by decide : 0 < 11) (by omega : 4 + 1 < U.card)]
    exact r.large
  · intro h1 j hj hk
    rw [digits, face_low v b (by decide : 0 < 11) (by omega : 1 + 1 < V.card)] at h1
    rw [digits, face_low v b (by omega : j < 11) (by omega : 1 + 1 < V.card)]
    exact r.small h1 j hj hk
  · intro j hj s
    have h1 := paired u v r.toRankSeries hu hv hj s
    rwa [face_view u a _ (j := j) (by omega : 5 + j ≤ 10) (by omega),
      face_view v b _ (j := j) (by omega : 2 + j ≤ 10) (by omega)] at h1
  · intro H u₂ v₂ w A B he
    exact large_law u a r.first hu he
  · intro L E J he
    exact small_law v b r.second hv he

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
