/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.PartialHadamard.Extension.FoldVoronoi

/-!
# A box that is a fundamental domain of the period lattice

The box `∏_i [b, b + w_i)` with `w_i = π/2`, except `w_{i₀} = π` for one coordinate `i₀`,
contains exactly one point of each orbit of the period lattice
`(π/2) · {m ∈ ℤ^k : ∑_a m_a even}`.
-/

public section

namespace HadamardCount.PartialHadamard

open MeasureTheory
open scoped ENNReal Pointwise HadamardCount.PartialHadamard

/-- The box `∏_i [b, b + w_i)` has width `w_{i₀} = π` and width `w_i = π/2` for `i ≠ i₀`. -/
@[expose]
noncomputable def doubleBox {k : ℕ} (i₀ : Fin k) (b : ℝ) :
    Set (Fin k → ℝ) :=
  Set.pi Set.univ fun i =>
    Set.Ico b (b + (if i = i₀ then (2:ℝ) else 1) * (Real.pi/2))

private theorem doubleBox_mem_iff_scaled {k : ℕ} (i₀ : Fin k) (b : ℝ)
    (θ : Fin k → ℝ) (m : Fin k → ℤ) :
    θ - scaleIntegerVectors (Real.pi/2) m ∈ doubleBox i₀ b ↔
      ∀ i, (m i : ℝ) ≤ (θ i - b)/(Real.pi/2) ∧
        (θ i - b)/(Real.pi/2) < (m i : ℝ) + (if i=i₀ then (2:ℝ) else 1) := by
  have ha : 0 < Real.pi/2 := div_pos Real.pi_pos (by norm_num)
  simp only [doubleBox, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies]
  constructor <;> intro h i
  · constructor
    · apply (le_div_iff₀ ha).2
      have hh := (h i).1
      change b ≤ θ i - (Real.pi/2)*(m i : ℝ) at hh
      linarith
    · apply (div_lt_iff₀ ha).2
      have hh := (h i).2
      change θ i - (Real.pi/2)*(m i : ℝ) <
        b+(if i=i₀ then (2:ℝ) else 1)*(Real.pi/2) at hh
      linarith
  · change b ≤ θ i - (Real.pi/2)*(m i : ℝ) ∧
      θ i - (Real.pi/2)*(m i : ℝ) < b+(if i=i₀ then (2:ℝ) else 1)*(Real.pi/2)
    exact ⟨by linarith [(le_div_iff₀ ha).1 (h i).1],
      by linarith [(div_lt_iff₀ ha).1 (h i).2]⟩

private theorem doubleBox_exists_parity_index {k : ℕ} (i₀ : Fin k)
    (b : ℝ) (θ : Fin k → ℝ) :
    ∃ m : Fin k → ℤ, Even (∑ i, m i) ∧
      θ - scaleIntegerVectors (Real.pi/2) m ∈ doubleBox i₀ b := by
  classical
  let x (i : Fin k) := (θ i - b)/(Real.pi/2)
  let d (i : Fin k) : ℤ := ⌊x i⌋
  let δ : ℤ := if Even (∑ i, d i) then 0 else 1
  let m (i : Fin k) : ℤ := d i - (if i=i₀ then δ else 0)
  have hsum : (∑ i, m i) = (∑ i, d i)-δ := by
    simp [m, Finset.sum_sub_distrib]
  have hme : Even (∑ i, m i) := by
    rw [hsum]
    by_cases h : Even (∑ i, d i)
    · have hd : δ=0 := ite_eq_left h
      rwa [hd, sub_zero]
    · have hodd := Int.not_even_iff_odd.mp h
      obtain ⟨q, hq⟩ := hodd
      have hd : δ=1 := ite_eq_right h
      rw [hd, hq]
      exact ⟨q, by ring⟩
  refine ⟨m, hme, (doubleBox_mem_iff_scaled i₀ b θ m).2 ?_⟩
  intro i
  have hl : (d i : ℝ) ≤ x i := Int.floor_le (x i)
  have hu : x i < (d i : ℝ) + 1 := Int.lt_floor_add_one (x i)
  change (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + _
  by_cases hi : i=i₀
  · by_cases he : Even (∑ j, d j)
    · simp only [m, δ, ite_eq_left hi, ite_eq_left he, sub_zero]
      exact ⟨hl, by linarith⟩
    · simp only [m, δ, ite_eq_left hi, ite_eq_right he, Int.cast_sub, Int.cast_one]
      exact ⟨by linarith, by linarith⟩
  · simpa [m, hi] using And.intro hl hu

private theorem doubleBox_unique_parity_index {k : ℕ} (i₀ : Fin k)
    (b : ℝ) (θ : Fin k → ℝ) (m m' : Fin k → ℤ)
    (hm : Even (∑ i, m i)) (hm' : Even (∑ i, m' i))
    (hB : θ - scaleIntegerVectors (Real.pi/2) m ∈ doubleBox i₀ b)
    (hB' : θ - scaleIntegerVectors (Real.pi/2) m' ∈ doubleBox i₀ b) :
    m=m' := by
  classical
  have h := (doubleBox_mem_iff_scaled i₀ b θ m).1 hB
  have h' := (doubleBox_mem_iff_scaled i₀ b θ m').1 hB'
  have haway : ∀ i, i ≠ i₀ → m i = m' i := by
    intro i hi
    have h₁ := h i
    have h₂ := h' i
    simp only [ite_eq_right hi] at h₁ h₂
    exact (Int.floor_eq_iff.mpr h₁).symm.trans (Int.floor_eq_iff.mpr h₂)
  have hh :
      (∑ i : Fin k, m i) - (∑ i : Fin k, m' i) = m i₀ - m' i₀ := by
    rw [← Finset.sum_erase_add (a := i₀) Finset.univ m (Finset.mem_univ i₀),
      ← Finset.sum_erase_add (a := i₀) Finset.univ m' (Finset.mem_univ i₀)]
    have he :
        (∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, m i) =
          ∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, m' i :=
      Finset.sum_congr rfl (fun i hi => haway i (Finset.mem_erase.mp hi).1)
    rw [he]
    ring
  have hEven : Even (m i₀-m' i₀) := hh ▸ hm.sub hm'
  have hlt₁ : m i₀ < m' i₀ + 2 := by
    have h₁ := h i₀
    have h₂ := h' i₀
    have hh : (m i₀ : ℝ) < (m' i₀ : ℝ) + 2 := by
      simpa using h₁.1.trans_lt h₂.2
    exact_mod_cast hh
  have hlt₂ : m' i₀ < m i₀ + 2 := by
    have h₁ := h i₀
    have h₂ := h' i₀
    have hh : (m' i₀ : ℝ) < (m i₀ : ℝ) + 2 := by
      simpa using h₂.1.trans_lt h₁.2
    exact_mod_cast hh
  have hinside : m i₀ = m' i₀ := by obtain ⟨q, hq⟩ := hEven; omega
  funext i
  by_cases hi : i=i₀
  · simpa [hi] using hinside
  · exact haway i hi

/-- The box is a fundamental domain of the period lattice. -/
theorem doubleBox_isAddFundamentalDomain {k : ℕ} (i₀ : Fin k) (b : ℝ) :
    IsAddFundamentalDomain (evenLattice k) (doubleBox i₀ b) volume := by
  classical
  let L := evenLattice k
  have hmeas : MeasurableSet (doubleBox i₀ b) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet (fun θ => ?_)
  obtain ⟨m, hm, hB⟩ := doubleBox_exists_parity_index i₀ b θ
  have hm' : scaleIntegerVectors (Real.pi/2) m ∈ L := ⟨m, hm, rfl⟩
  let g : L := ⟨-scaleIntegerVectors (Real.pi/2) m, L.neg_mem hm'⟩
  refine ⟨g, ?_, ?_⟩
  · change -scaleIntegerVectors (Real.pi/2) m + θ ∈ _
    simpa [sub_eq_add_neg, add_comm] using hB
  · intro g' hg'
    obtain ⟨p, hp, hpval⟩ := g'.property
    have hpBox : θ - scaleIntegerVectors (Real.pi/2) (-p) ∈ doubleBox i₀ b := by
      change (g' : Fin k → ℝ) + θ ∈ _ at hg'
      simpa [map_neg, sub_neg_eq_add, hpval, add_comm] using hg'
    have hi := doubleBox_unique_parity_index i₀ b θ (-p) m
      ((evenIntegers k).neg_mem hp) hm hpBox hB
    apply Subtype.ext
    change (g' : Fin k → ℝ) = -scaleIntegerVectors (Real.pi/2) m
    rw [← hpval, ← hi, map_neg, neg_neg]

end HadamardCount.PartialHadamard
