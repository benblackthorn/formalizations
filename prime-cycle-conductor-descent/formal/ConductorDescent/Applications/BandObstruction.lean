module

public import ConductorDescent.Applications.BandFrobenius
public import ConductorDescent.Applications.LeastCandidate

/-!
# The spectral obstruction to stabilization

Every minimum counterexample has equal spans between three
and twenty-four. For each choice of primitive time root, one
of two frequencies has a common nonunitary zero. At span
three the zero belongs to the time field itself.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open Polynomial BinaryOverlap

variable {U V : Heights} {a b : ℤ} {w : ℕ}
variable {K : Type*} [Field K] {ω : K} {j : ZMod 29}
variable [CharP K 5] [IsAlgClosed K]

/-- A common root in an extension of the time field of degree at most w − 2. -/
@[expose]
def Test (ω : K) (U V : Heights) (a b : ℤ) (w : ℕ) : Prop :=
  ∃ j : ZMod 29, (j = 1 ∨ j = 2) ∧ ∃ x : K,
    Shared (rowPoly ω j U a) (rowPoly ω j V b) x ∧
    ∃ n : ℕ, 0 < n ∧ n + 2 ≤ w ∧ x ^ (5 ^ (14 * n) : ℕ) = x

theorem restrictions (hω : IsPrimitiveRoot ω 29) {n : ℕ}
    (h : MinimalMotion.Candidate n U V) (hc : Counts 0 U V) :
    ∃ a b w, 3 ≤ w ∧ w ≤ 24 ∧ Band U a w ∧ Band V b w ∧ Test ω U V a b w := by
  obtain ⟨a, r, hu⟩ := exists_band h.split.1
  obtain ⟨b, s, hv⟩ := exists_band h.split.2
  obtain rfl := equal_spans hu hv hc
  have ht := bounded_root hω hu hv hc (h.full.imp hu.inner hv.inner)
  have hl : 3 ≤ r := by
    obtain ⟨_, _, _, _, m, hm, hn, _⟩ := ht
    omega
  have hi : r ≤ 24 := by
    obtain ⟨i, hi⟩ := hu.low
    obtain ⟨k, hk⟩ := hu.high
    have := abs_le.mp (h.limited.1 i)
    have := abs_le.mp (h.limited.1 k)
    omega
  exact ⟨a, b, r, hl, hi, hu, hv, ht⟩

theorem failure_iff_bands (hω : IsPrimitiveRoot ω 29) :
    ¬StableFrom 2 ↔
      ∃ n < 327, ∃ U V, MinimalMotion.Candidate n U V ∧
        (∃ a b w, 3 ≤ w ∧ w ≤ 24 ∧ Band U a w ∧ Band V b w ∧ Test ω U V a b w) ∧
        ∃ A B, Frame A B U V 5 := by
  rw [MinimalMotion.failure_iff_candidate]
  constructor
  · rintro ⟨n, hn, X, Y, h, A, B, hf⟩
    exact ⟨n, hn, X, Y, h, restrictions hω h (hf.counts 0), A, B, hf⟩
  rintro ⟨n, hn, X, Y, h, _, hf⟩
  exact ⟨n, hn, X, Y, h, hf⟩

end ConductorDescent.HeightFactors
