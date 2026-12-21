module

public import WMultiBase

/-! # Deterministic correctness of the truncated telescoping product -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem not_bad_of_lastFailure_le {R : ℕ} (bad : Level R → Prop) {j : Level R}
    (hle : lastFailure (R := R) bad ≤ j.val) : ¬ bad j := by
  intro hbad
  have hsup : (if bad j then j.val + 1 else 0) ≤ lastFailure (R := R) bad :=
    Finset.le_sup (f := fun k : Level R => if bad k then k.val + 1 else 0) (Finset.mem_univ j)
  simp only [hbad, ↓reduceIte] at hsup
  omega

private theorem delta_eq_zero_of_lastFailure_lt {n R : ℕ} {A : Level R → CM n}
    {x y : Word n} {v : ℂ} {j : Level R}
    (hlt : lastFailure (R := R) (fun k => A k x y ≠ v) < j.val) :
    delta A j x y = 0 := by
  have hpos : 0 < j.val := Nat.zero_lt_of_lt hlt
  have hj : A j x y = v :=
    not_ne_iff.mp (not_bad_of_lastFailure_le (fun k => A k x y ≠ v) (Nat.le_of_lt hlt))
  have hprev : A ⟨j.val - 1, by omega⟩ x y = v :=
    not_ne_iff.mp (not_bad_of_lastFailure_le (fun k => A k x y ≠ v)
      (j := ⟨j.val - 1, by omega⟩) (Nat.le_sub_one_of_lt hlt))
  simp [delta, hpos, hj, hprev]

private theorem sum_delta {n R : ℕ} (A : Level R → CM n) (x y : Word n) :
    (∑ j : Level R, delta A j x y) = A (Fin.last R) x y := by
  let g : ℕ → ℂ
    | 0 => 0
    | k + 1 => if hk : k < R + 1 then A ⟨k, hk⟩ x y else 0
  have hterm (j : Level R) : delta A j x y = g (j.val + 1) - g j.val := by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero =>
      simp [delta, g]
    | succ m =>
      have hm : m < R := Nat.lt_of_succ_lt_succ hk
      simp [delta, g, hm, hm.le]
  calc
    (∑ j : Level R, delta A j x y)
        = ∑ j : Fin (R + 1), (g (j.val + 1) - g j.val) :=
      Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑ k ∈ Finset.range (R + 1), (g (k + 1) - g k) :=
      Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) (R + 1)
    _ = g (R + 1) - g 0 := Finset.sum_range_sub g (R + 1)
    _ = A (Fin.last R) x y := by
      simp [g, Fin.last]

/-- If the total last-failure index across coordinates is at most `R`, then the truncated
telescoping product equals the product of the target entries. -/
theorem estimate_correct {I : Type} [Fintype I] {n R : ℕ}
    (M : I → Level R → CM n) (f : I → Table n) (x y : Word n)
    (h : (∑ i, lastFailure (R := R) (fun j => M i j x y ≠ (f i x y : ℂ))) ≤ R) :
    estimate M x y = ((∏ i, f i x y : ℝ) : ℂ) := by
  let L (i : I) : ℕ := lastFailure (R := R) (fun j => M i j x y ≠ (f i x y : ℂ))
  have hsumL : (∑ i, L i) ≤ R := h
  have hvanish : ∀ j ∈ (Finset.univ : Finset (I → Level R)), j ∉ bins I R →
      (∏ i, delta (M i) (j i) x y) = 0 := by
    intro j _ hnot
    have hgt : R < ∑ i, (j i).val := by
      simpa [bins] using hnot
    have hltSum : (∑ i, L i) < ∑ i, (j i).val := lt_of_le_of_lt hsumL hgt
    have hex : ∃ i : I, L i < (j i).val := by
      by_contra hno
      exact not_le_of_gt hltSum
        (Finset.sum_le_sum fun i _ => le_of_not_gt fun hi => hno ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (delta_eq_zero_of_lastFailure_lt hi)
  have hlast (i : I) : M i (Fin.last R) x y = (f i x y : ℂ) := by
    have hle : L i ≤ (Fin.last R).val := by
      calc
        L i ≤ ∑ k, L k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ R := hsumL
        _ = (Fin.last R).val := rfl
    exact not_ne_iff.mp (not_bad_of_lastFailure_le (fun j => M i j x y ≠ (f i x y : ℂ)) hle)
  calc
    estimate M x y
        = ∑ j ∈ bins I R, ∏ i, delta (M i) (j i) x y := by
      simp [estimate, Matrix.sum_apply]
    _ = ∑ j : I → Level R, ∏ i, delta (M i) (j i) x y :=
      Finset.sum_subset (Finset.subset_univ (bins I R)) hvanish
    _ = ∏ i : I, ∑ k : Level R, delta (M i) k x y :=
      (Fintype.prod_sum (fun i k => delta (M i) k x y)).symm
    _ = ∏ i : I, M i (Fin.last R) x y :=
      Finset.prod_congr rfl fun i _ => sum_delta (M i) x y
    _ = ∏ i : I, (f i x y : ℂ) :=
      Finset.prod_congr rfl fun i _ => hlast i
    _ = ((∏ i, f i x y : ℝ) : ℂ) :=
      (Complex.ofReal_prod _ _).symm

end WalshRank.Product
