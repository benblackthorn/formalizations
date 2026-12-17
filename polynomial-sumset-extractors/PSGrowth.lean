module

public import PSRows
import PSGrowthFibers

/-! Counting relations by combining initial rows and extensions in Lemma 4.2. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a m l d k q : ℕ}

private theorem exceptionCount_le (d q : ℕ) (X Z : Fin l → V m) :
    exceptionCount d q X Z ≤ l := by
  let W : Submodule F (Coeff m (d - 1)) := ⊥
  have hw : Module.finrank F W ≤ 4 * q := by simp [W]
  have hcard : (exceptionalColumns X Z W).card ≤ l := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (exceptionalColumns X Z W)
  exact le_trans (Nat.sInf_le ⟨W, hw, rfl⟩) hcard

private theorem count_by_fibers {α β : Type} [DecidableEq β] {A : Finset α}
    {B : Finset β} {f : α → β} (hmaps : Set.MapsTo f (A : Set α) B)
    (w b : ℕ) (hf : ∀ i ∈ B, (A.filter fun p => f p = i).card * w ≤ b) :
    A.card * w ≤ B.card * b := by
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  exact (Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private theorem growth_cost (hl : l = a * q) (hq : 1 ≤ q) (hm : m = a / 100) (E : ℕ) :
    (m * l + m * E + k * l / 20 + 16 * l) +
      ((a - m) * (l + 4 * q + 4) + a / 4 * (E / 16)) ≤
        a * l + k * l / 20 + 25 * l + (a - m) * (E / 16) := by
  have hal : a ≤ l := hl.symm ▸ Nat.le_mul_of_pos_right a hq
  have hml : m * l + (a - m) * l = a * l := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : m ≤ a)]
  have hrows : (a - m) * (4 * q + 4) ≤ 8 * l := by
    calc
      _ ≤ a * (8 * q) := Nat.mul_le_mul (Nat.sub_le ..) (by omega)
      _ = _ := by rw [mul_left_comm, hl]
  have hsave : m * E + a / 4 * (E / 16) ≤ (a - m) * (E / 16) + l := by
    have he := Nat.mul_le_mul_left m (show E ≤ 16 * (E / 16) + 15 by omega)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 16, Nat.mul_comm m 15] at he
    have hf := Nat.mul_le_mul_right (E / 16) (show 16 * m + a / 4 ≤ a - m by omega)
    rw [Nat.add_mul] at hf
    omega
  rw [add_assoc l (4 * q) 4, Nat.mul_add (a - m) l]
  omega

private theorem count_at_exceptions (hd : 2 ≤ d) (hr : OneRowBound d) (hl : l = a * q)
    (hq : 1 ≤ q) (hm : m = a / 100) (e : Fin m ↪ Fin a) (E : ℕ)
    (hi : Nat.card {p : (Fin l → V m) × (Fin l → V m) //
      Admissible d k q p.1 ∧ exceptionCount d q p.1 p.2 = E} ≤
        2 ^ (m * l + m * E + k * l / 20 + 16 * l))
    (A : Finset ((Fin l → V a) × (Fin l → V a)))
    (ha : ∀ p ∈ A, Admissible d k q (project e p.1) ∧ RelationAt d p.1 p.2 ∧
      exceptionCount d q (project e p.1) (project e p.2) = E) :
    A.card ≤ 2 ^ (a * l + k * l / 20 + 25 * l) := by
  let f (p : (Fin l → V a) × (Fin l → V a)) := (project e p.1, project e p.2)
  let B := Finset.univ.filter fun p : (Fin l → V m) × (Fin l → V m) =>
    Admissible d k q p.1 ∧ exceptionCount d q p.1 p.2 = E
  have hmaps : Set.MapsTo f (A : Set _) B := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha p hp).1, (ha p hp).2.2⟩
  let w : ℕ := 2 ^ ((a - m) * (E / 16))
  let b : ℕ := 2 ^ ((a - m) * (l + 4 * q + 4) + a / 4 * (E / 16))
  have hf (i) (hiB : i ∈ B) : (A.filter fun p => f p = i).card * w ≤ b := by
    obtain ⟨hadm, he⟩ := (Finset.mem_filter.mp hiB).2
    unfold w b
    rw [← he]
    apply relation_extension_count hd hr hq hl e i.1 i.2 hadm.1
    intro p hp
    obtain ⟨h, heq⟩ := Finset.mem_filter.mp hp
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq, (ha p h).2.1⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hi
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w from Nat.pow_pos (by decide))
  calc
    A.card * w ≤ B.card * b := count_by_fibers hmaps w b hf
    _ ≤ 2 ^ (m * l + m * E + k * l / 20 + 16 * l) * b := Nat.mul_le_mul_right b hi
    _ ≤ _ := by
      unfold w b
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (growth_cost hl hq hm E)

/-- The initial pair count and the one-row estimate bound all relations for each
ordered selection of the initial coordinates. -/
theorem row_growth (d : ℕ) (hd : 2 ≤ d) : RowGrowth d := by
  intro hi hr
  obtain ⟨K, hK⟩ := hi
  refine ⟨max K 130, ?_⟩
  intro a k q hk hka hak hq hqk e
  let l := a * q
  let A := Finset.univ.filter fun p : (Fin l → V a) × (Fin l → V a) =>
    Admissible d k q (project e p.1) ∧ RelationAt d p.1 p.2
  let exceptions (p : (Fin l → V a) × (Fin l → V a)) :=
    exceptionCount d q (project e p.1) (project e p.2)
  have hmaps : Set.MapsTo exceptions (A : Set _) (Finset.range (l + 1)) := by
    intro p _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (exceptionCount_le _ _ _ _))
  have hinit := hK a k q (le_trans (le_max_left ..) hk) hka hak hq hqk
  have hf (E : ℕ) (_ : E ∈ Finset.range (l + 1)) :
      (A.filter fun p => exceptions p = E).card * 1 ≤ 2 ^ (a * l + k * l / 20 + 25 * l) := by
    rw [mul_one]
    apply count_at_exceptions hd hr rfl hq rfl e E (hinit E)
    intro p hp
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hadm, hrel⟩ := (Finset.mem_filter.mp h).2
    exact ⟨hadm, hrel, he⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum := count_by_fibers hmaps 1 _ hf
  rw [mul_one, Finset.card_range] at hsum
  calc
    A.card ≤ (l + 1) * 2 ^ (a * l + k * l / 20 + 25 * l) := hsum
    _ ≤ 2 ^ l * 2 ^ (a * l + k * l / 20 + 25 * l) :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ ≤ 2 ^ (a * l + k * l / 4) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_right l (show 130 ≤ k by omega)
      omega

end PolynomialSums
