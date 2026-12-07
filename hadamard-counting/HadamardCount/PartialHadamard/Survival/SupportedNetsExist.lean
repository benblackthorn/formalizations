/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Good
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The nets `𝒩_S` exist

For each set `S` of columns, a maximal `1/2`-separated set of unit vectors supported on `S`
covers them within distance `1/2`, and a volume packing bound gives it at most `5^|S|`
points. `supportedNetsExist` chooses one for every `S`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

private def unitSeparated {E : Type*} [NormedAddCommGroup E] (s : Finset E) : Prop :=
  (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/2 ≤ ‖x-y‖

private theorem unitSeparated_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Finset E} (hs : unitSeparated s) :
    s.card ≤ 5 ^ Module.finrank ℝ E := by
  let scale : E ↪ E :=
    ⟨fun x => (2 : ℝ) • x, by
      intro a b h
      have h' := congrArg (fun x : E => (1 / 2 : ℝ) • x) h
      simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using h'⟩
  rw [← Finset.card_map scale]
  apply Besicovitch.card_le_of_separated
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change ‖(2 : ℝ) • y‖ ≤ _
    rw [norm_smul, hs.1 y hy]
    norm_num
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have hab : a ≠ b := fun h => hne (congrArg scale h)
    change 1 ≤ ‖(2 : ℝ) • a - (2 : ℝ) • b‖
    rw [← smul_sub, norm_smul]
    norm_num
    linarith [hs.2 a ha b hb hab]

private theorem unitSeparated_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ s : Finset E, unitSeparated s ∧ s.card ≤ 5 ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x-y‖ ≤ 1/2 := by
  classical
  let m := 5 ^ Module.finrank ℝ E
  let sizes := (Finset.range (m+1)).filter
    (fun k => ∃ s : Finset E, unitSeparated s ∧ s.card = k)
  have hne : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos m, ⟨∅, by simp [unitSeparated], rfl⟩⟩
  let M := sizes.max' hne
  have hM : M ∈ sizes := Finset.max'_mem _ _
  obtain ⟨s, hs, hscard⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨s, hs, unitSeparated_card hs, ?_⟩
  intro x hx
  by_contra! hcover
  have hnot : x ∉ s := by
    intro h
    have hbad := hcover x h
    rw [sub_self, norm_zero] at hbad
    norm_num at hbad
  have hi : unitSeparated (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.1 y hy
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha₀ | ha₁
      · subst a
        rcases Finset.mem_insert.mp hb with hb₀ | hb₁
        · exact (hab hb₀.symm).elim
        · exact (hcover b hb₁).le
      · rcases Finset.mem_insert.mp hb with hb₀ | hb₁
        · subst b
          rw [norm_sub_rev]
          exact (hcover a ha₁).le
        · exact hs.2 a ha₁ b hb₁ hab
  have hcard : (insert x s).card ≤ m := unitSeparated_card hi
  have hm : (insert x s).card ∈ sizes := by
    simp only [sizes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨insert x s, hi, rfl⟩⟩
  have hu : (insert x s).card ≤ M := Finset.le_max' sizes _ hm
  rw [Finset.card_insert_of_notMem hnot, hscard] at hu
  omega

private noncomputable def extendSupported {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ S) : Fin n → ℝ := fun j =>
  if h : j ∈ S then x ⟨j,h⟩ else 0

private noncomputable def restrictSupported {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → ℝ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (fun j : S => w j)

private theorem extendSupported_apply_mem {n : ℕ} {S : Finset (Fin n)}
    (x : EuclideanSpace ℝ S) {j : Fin n} (hj : j ∈ S) :
    extendSupported S x j = x ⟨j,hj⟩ := by
  simp [extendSupported, hj]

private theorem extendSupported_apply_notMem {n : ℕ} {S : Finset (Fin n)}
    (x : EuclideanSpace ℝ S) {j : Fin n} (hj : j ∉ S) :
    extendSupported S x j = 0 := by
  simp [extendSupported, hj]

private theorem extendSupported_injective {n : ℕ} (S : Finset (Fin n)) :
    Function.Injective (extendSupported S) := by
  intro a b hab
  ext j
  simpa [extendSupported, j.property] using congrFun hab j.val

private theorem extendSupported_restrict {n : ℕ} (S : Finset (Fin n)) {w : Fin n → ℝ}
    (h : ∀ j ∉ S, w j = 0) : extendSupported S (restrictSupported S w) = w := by
  funext j
  by_cases hj : j ∈ S
  · rw [extendSupported_apply_mem _ hj]
    rfl
  · rw [extendSupported_apply_notMem _ hj, h j hj]

private theorem squaredNorm_extendSupported {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ S) : squaredNorm (extendSupported S x) = ‖x‖^2 := by
  unfold squaredNorm
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (f := fun j => (extendSupported S x j)^2)
    (fun j _ hj => by simp [extendSupported_apply_notMem x hj])]
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl (fun j _ => by rw [extendSupported_apply_mem _ j.property])

private theorem squaredDistance_extendSupported {n : ℕ} (S : Finset (Fin n))
    (x y : EuclideanSpace ℝ S) :
    squaredDistance (extendSupported S x) (extendSupported S y) = ‖x-y‖^2 := by
  have h : (fun j => extendSupported S x j - extendSupported S y j) =
      extendSupported S (x-y) := by
    funext j
    by_cases hj : j ∈ S
    · simp only [extendSupported_apply_mem _ hj]
      rfl
    · simp only [extendSupported_apply_notMem _ hj, sub_zero]
  change squaredNorm (fun j => extendSupported S x j - extendSupported S y j) = _
  rw [h, squaredNorm_extendSupported]

theorem exists_supportedSet {n : ℕ} (S : Finset (Fin n)) :
    ∃ V : Finset (Fin n → ℝ),
      (∀ v ∈ V, supportedUnit S v) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → 1/4 ≤ squaredDistance u v) ∧
      (∀ w : Fin n → ℝ, supportedUnit S w →
        ∃ v ∈ V, squaredDistance w v ≤ 1/4) ∧ V.card ≤ 5 ^ S.card := by
  classical
  obtain ⟨Q, hQ, hcard, hcover⟩ := unitSeparated_exists (E := EuclideanSpace ℝ S)
  let e : EuclideanSpace ℝ S ↪ (Fin n → ℝ) :=
    ⟨extendSupported S, extendSupported_injective S⟩
  refine ⟨Q.map e, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    constructor
    · change squaredNorm (extendSupported S y) = 1
      rw [squaredNorm_extendSupported, hQ.1 y hy, one_pow]
    · exact fun j hj => extendSupported_apply_notMem y hj
  · intro u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    change 1/4 ≤ squaredDistance (extendSupported S x) (extendSupported S y)
    rw [squaredDistance_extendSupported]
    have hsep := hQ.2 x hx y hy (fun h => hne (congrArg e h))
    have h := pow_le_pow_left₀ (show 0 ≤ (1/2 : ℝ) by norm_num) hsep 2
    norm_num at h ⊢
    exact h
  · intro w hw
    let x := restrictSupported S w
    have hh : extendSupported S x = w := extendSupported_restrict S hw.2
    have hunit : ‖x‖ = 1 := by
      have h := squaredNorm_extendSupported S x
      rw [hh, hw.1] at h
      apply (sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).1
      simpa using h.symm
    obtain ⟨y, hy, hclose⟩ := hcover x hunit
    refine ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    change squaredDistance w (extendSupported S y) ≤ _
    rw [← hh, squaredDistance_extendSupported]
    have h := pow_le_pow_left₀ (norm_nonneg _) hclose 2
    norm_num at h ⊢
    exact h
  · rw [Finset.card_map]
    simpa [finrank_euclideanSpace] using hcard

/-- A choice of the nets `𝒩_S` of Section 4.2: for each `S`, a `1/2`-separated set of at most
`5^|S|` unit vectors supported on `S` that covers them within distance `1/2`. -/
@[expose]
noncomputable def supportedNetsExist (n t : ℕ) : SupportedNets n t := by
  classical
  let nets (S : Finset (Fin n)) := Classical.choose (exists_supportedSet S)
  have hnets (S : Finset (Fin n)) := Classical.choose_spec (exists_supportedSet S)
  exact ⟨nets, (fun S => (hnets S).1), (fun S => (hnets S).2.1),
    (fun S _ _ => (hnets S).2.2.1), (fun S => (hnets S).2.2.2)⟩

end HadamardCount.PartialHadamard
