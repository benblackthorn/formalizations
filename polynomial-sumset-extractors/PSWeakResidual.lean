module

public import PSWeakBuildData
import Mathlib.Data.Nat.Choose.Bounds

/-! Residual coefficients and the final linear correction for a weak program. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {p t s d D : ℕ}

/-- A slot holds a monomial padded to degree `d`, with at most one mask variable set aside. -/
private abbrev ResidualSlot (t s d : ℕ) :=
  Option (Fin s) × {u : Finset ((Fin t ⊕ Fin s) ⊕ Fin d) // u.card = d}

private def slotValue (d : ℕ) (y : V t) (w : V s) (r : ResidualSlot t s d) : F :=
  r.1.elim 1 w * (mon y r.2.val.toLeft.toLeft * mon w r.2.val.toLeft.toRight)

private theorem slot_count (t s d : ℕ) :
    Fintype.card (ResidualSlot t s d) ≤ (s + 1) * (t + s + d) ^ d := by
  simp only [ResidualSlot, Fintype.card_prod, Fintype.card_option, Fintype.card_finset_len,
    Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

private theorem padded_slot (i : Option (Fin s)) (B : Finset (Fin t)) (C : Finset (Fin s))
    (h : B.card + C.card ≤ d) :
    ∃ r : ResidualSlot t s d, ∀ y w,
      slotValue d y w r = i.elim 1 w * (mon y B * mon w C) := by
  obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := d - (B.card + C.card)) (by simp)
  refine ⟨(i, ⟨(B.disjSum C).disjSum u, ?_⟩), fun y w => ?_⟩
  · rw [Finset.card_disjSum, Finset.card_disjSum, hu, Nat.add_sub_of_le h]
  · simp only [slotValue, Finset.toLeft_disjSum, Finset.toRight_disjSum]

private theorem residual_slot (B : Finset (Fin t)) (C : Finset (Fin s))
    (hsize : B.card + C.card ≤ d + 1) (h : B.card + C.card ≤ d ∨ C.Nonempty) :
    ∃ r : ResidualSlot t s d, ∀ y w, slotValue d y w r = mon y B * mon w C := by
  rcases h with hlow | ⟨i, hi⟩
  · obtain ⟨r, hr⟩ := padded_slot none B C hlow
    exact ⟨r, fun y w => (hr y w).trans (one_mul _)⟩
  · have herase := Finset.card_erase_add_one hi
    obtain ⟨r, hr⟩ := padded_slot (some i) B (C.erase i)
      (show B.card + (C.erase i).card ≤ d by omega)
    refine ⟨r, fun y w => ?_⟩
    rw [hr, mul_left_comm]
    exact congrArg (mon y B * ·) (Finset.mul_prod_erase C w hi)

private theorem split_blocks (u : Finset (Fin (p + t + s))) :
    ∃ (A : Finset (Fin p)) (B : Finset (Fin t)) (C : Finset (Fin s)),
      A.card + B.card + C.card = u.card ∧ ∀ (x : V p) (y : V t) (w : V s),
        mon (Fin.append (Fin.append x y) w) u = mon x A * (mon y B * mon w C) := by
  let e : (Fin p ⊕ Fin t) ⊕ Fin s ≃ Fin (p + t + s) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let v := u.map e.symm.toEmbedding
  refine ⟨v.toLeft.toLeft, v.toLeft.toRight, v.toRight, ?_, ?_⟩
  · rw [Finset.card_toLeft_add_card_toRight, Finset.card_toLeft_add_card_toRight,
      Finset.card_map]
  intro x y w
  calc
    mon (Fin.append (Fin.append x y) w) u =
        ∏ i ∈ v, Fin.append (Fin.append x y) w (e i) := by simp [v, mon]
    _ = _ := by
      rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight,
        Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
      simp [e, mon, mul_assoc]

/-- A prefix-dependent term outside the record has one prefix variable and no mask variable. -/
private theorem split_term (hD : D ≤ d + 2) (u : Term (p + t + s) D) (a : F) :
    ∃ (r : V p → ResidualSlot t s d → F) (L : V t → V p →ₗ[F] F),
      (D ≤ d + 1 → L = 0) ∧ ∀ x x' y w,
        a * mon (Fin.append (Fin.append x y) w) u.val -
          a * mon (Fin.append (Fin.append x' y) w) u.val =
          (r x - r x') ⬝ᵥ slotValue d y w + L y (x - x') := by
  obtain ⟨A, B, C, hcard, hmon⟩ := split_blocks u.val
  by_cases hA : A = ∅
  · refine ⟨0, 0, fun _ => rfl, fun x x' y w => ?_⟩
    rw [hmon, hmon, hA]
    simp [mon]
  have hpos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hA)
  have hbound := u.property
  by_cases h : B.card + C.card ≤ d ∨ C.Nonempty
  · obtain ⟨i, hi⟩ := residual_slot B C (d := d) (by omega) h
    refine ⟨fun x => Pi.single i (a * mon x A), 0, fun _ => rfl, fun x x' y w => ?_⟩
    rw [hmon, hmon, sub_dotProduct, single_dotProduct, single_dotProduct, hi]
    simp [mul_assoc]
  obtain ⟨hdeg, hempty⟩ := not_or.mp h
  have hC := Finset.not_nonempty_iff_eq_empty.mp hempty
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  refine ⟨0, fun y => (a * mon y B) • (LinearMap.proj j : V p →ₗ[F] F),
    fun h => by omega, fun x x' y w => ?_⟩
  rw [hmon, hmon, hC, map_sub]
  simp [mon, mul_left_comm, mul_comm]

/-- Equal coefficient records leave only a linear correction in the prefix. It vanishes
when the degree is at most `d + 1`. -/
theorem weak_residual_split : WeakResidualSplit := by
  intro p t s d D hD f
  obtain ⟨e⟩ : Nonempty (ResidualSlot t s d ↪ Fin ((s + 1) * (t + s + d) ^ d)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact slot_count t s d)
  choose r L hzero hterm using fun u => split_term hD u (f u)
  let record (x : V p) := ∑ u, r u x
  refine ⟨fun x => Function.extend e (record x) 0, fun y => ∑ u, L u y, ?_, ?_⟩
  · intro h
    funext y
    simp [fun u => hzero u h]
  intro x x' y w heq
  have hr : record x = record x' := by
    funext i
    simpa only [e.injective.extend_apply] using congrFun heq (e i)
  unfold record at hr
  apply sub_eq_iff_eq_add'.mp
  simp only [eval, ← Finset.sum_sub_distrib, hterm]
  rw [Finset.sum_add_distrib, ← sum_dotProduct, Finset.sum_sub_distrib,
    hr, sub_self, zero_dotProduct, zero_add, LinearMap.sum_apply]

end PolynomialSums
