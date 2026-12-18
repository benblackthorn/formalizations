module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Interval.Normalization
import ConductorDescent.Interval.Counting
import ConductorDescent.Boundary.Roots

/-!
# Counts from normalization

The inverse of the negative row sum gives a single map on all pairs.
A normalized pair has the prescribed fibre under this map, and the
finite disjoint union also covers an empty set of pairs.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k r : ℕ} {G : Type u} [Group G] [Fintype G]

/-- Enlarging the alphabet preserves ordered pairs before normalization. -/
theorem pairs_mono (dv : r ∣ k) : legendrePairs r G ⊆ legendrePairs k G := by
  rintro P ⟨ha, hb, lag⟩
  exact ⟨fun x => letter_of_dvd dv (ha x), fun x => letter_of_dvd dv (hb x), lag⟩

/-- There are finitely many normalized ordered pairs over a finite alphabet. -/
theorem normalized_finite (hk : 0 < k) : (normalizedPairs k G).Finite := by
  have rows : {W : G → ℂ | ∀ x, W x ∈ roots k}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_of_encard_eq_coe (encard_roots hk)
  exact (rows.prod rows).subset (fun _ h => ⟨h.1.1, h.1.2.1⟩)

/-- The two multipliers are determined as soon as both target sums are fixed. -/
private noncomputable def normalize (Q : (G → ℂ) × (G → ℂ)) :=
  (phase (-(rowSum Q.1)⁻¹) Q.1, phase (-(rowSum Q.2)⁻¹) Q.2)

private theorem normalize_eq {P Q : (G → ℂ) × (G → ℂ)} (hp : P ∈ normalizedPairs k G)
    {a b : ℂ} (eq : (phase a Q.1, phase b Q.2) = P) : normalize Q = P := by
  subst P
  have factor (A : G → ℂ) (a : ℂ) (ha : rowSum (phase a A) = -1) : -(rowSum A)⁻¹ = a := by
    have ne : rowSum A ≠ 0 := by intro h; simp [rowSum_phase, h] at ha
    exact phase_unique A (by simp [rowSum_phase, ne]) ha
  rw [normalize, factor Q.1 a hp.2.1, factor Q.2 b hp.2.2]

/-- Restricting the target set to any chosen normalized pairs still
gives exactly two independent phases over each pair. -/
theorem count_selected (hk : 0 < k) (n : 1 < Fintype.card G)
    {T : Set ((G → ℂ) × (G → ℂ))} (sub : T ⊆ normalizedPairs k G) :
    (⋃ P ∈ T, normalizationFibre k P).encard = ↑(k ^ 2) * T.encard := by
  let S := ⋃ P ∈ T, normalizationFibre k P
  have maps : Set.MapsTo normalize S T := by
    intro Q hQ
    obtain ⟨P, hp, _, a, _, b, _, eq⟩ := Set.mem_iUnion₂.mp hQ
    rwa [normalize_eq (sub hp) eq]
  apply encard_fibres ((normalized_finite hk).subset sub) normalize maps
  intro P hP
  have fibre : {Q ∈ S | normalize Q = P} = normalizationFibre k P := by
    ext Q
    constructor
    · rintro ⟨hs, rfl⟩
      obtain ⟨R, hr, hx⟩ := Set.mem_iUnion₂.mp hs
      obtain ⟨a, _, b, _, eq⟩ := hx.2
      rw [normalize_eq (sub hr) eq]
      exact hx
    · intro hx
      refine ⟨Set.mem_iUnion₂.mpr ⟨P, hP, hx⟩, ?_⟩
      obtain ⟨_, a, _, b, _, eq⟩ := hx
      exact normalize_eq (sub hP) eq
  rw [fibre, normalization_fibres k G hk n P (sub hP)]

/-- When every pair admits normalization, its two phases account for the
entire factor between the two counts. -/
theorem count_pairs (hk : 0 < k) (n : 1 < Fintype.card G)
    (hn : ∀ Q ∈ legendrePairs k G, ∃ a ∈ roots k, ∃ b ∈ roots k,
      (phase a Q.1, phase b Q.2) ∈ normalizedPairs k G) :
    (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard := by
  rw [← count_selected hk n (Set.Subset.refl (normalizedPairs k G))]
  congr 1
  ext Q
  constructor
  · intro hQ
    obtain ⟨a, ha, b, hb, hp⟩ := hn Q hQ
    exact Set.mem_iUnion₂.mpr ⟨_, hp, hQ, a, ha, b, hb, rfl⟩
  · intro hQ
    obtain ⟨_, _, hp⟩ := Set.mem_iUnion₂.mp hQ
    exact hp.1

/-- Equal normalized sets give the ordered count formula, even when both
sets are empty. -/
theorem count_transfer (dv : r ∣ k)
    (big : (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard)
    (small : (legendrePairs r G).encard = ↑(r ^ 2) * (normalizedPairs r G).encard)
    (eq : normalizedPairs k G = normalizedPairs r G) :
    (legendrePairs k G).encard = ↑((k / r) ^ 2) * (legendrePairs r G).encard := by
  rw [big, eq, small, ← mul_assoc, ← Nat.cast_mul, ← mul_pow, Nat.div_mul_cancel dv]

end ConductorDescent.Interval
