module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Erase

public section

/- No Fourier, rank, or numerical census premise. -/
noncomputable section
namespace RF.T41.Uniform

variable {α : Type} [Fintype α] [DecidableEq α]

private def hit (k : ℕ) (S : Finset α) : ℤ :=
  if k < S.card then (-1 : ℤ)^S.card else 0

private def avoid (z : α) : Finset (Finset α) :=
  Finset.univ.filter fun S => z ∉ S

private theorem pair_at (z : α) (f : Finset α → ℤ) :
    (∑ S, f S) = ∑ S ∈ avoid z, (f S + f (insert z S)) := by
  have e : (∑ S ∈ avoid z, f (insert z S)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => z ∈ S), f S := by
    refine Finset.sum_bij (fun S _ => insert z S) ?_ ?_ ?_ ?_
    · exact fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self z S⟩
    · intro S hs T ht h
      have u := congrArg (fun V : Finset α => V.erase z) h
      change (insert z S).erase z = (insert z T).erase z at u
      rw [Finset.erase_insert (Finset.mem_filter.mp hs).2,
          Finset.erase_insert (Finset.mem_filter.mp ht).2] at u
      exact u
    · intro T ht
      exact ⟨T.erase z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase z T⟩,
        Finset.insert_erase (Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ => rfl
  rw [Finset.sum_add_distrib, e, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset α => z ∈ S) f).symm

omit [Fintype α] in
private theorem edge (z : α) (k : ℕ) (S : Finset α) (hz : z ∉ S) :
    hit k S + hit k (insert z S) = if S.card = k then (-1 : ℤ)^(k+1) else 0 := by
  unfold hit
  rw [Finset.card_insert_of_notMem hz]
  rcases lt_trichotomy S.card k with h | h | h
  · rw [ite_eq_right (by omega : ¬ k < S.card), ite_eq_right (by omega : ¬ k < S.card+1),
        ite_eq_right h.ne, zero_add]
  · rw [h, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl, zero_add]
  · rw [ite_eq_left h, ite_eq_left (by omega : k < S.card+1), ite_eq_right h.ne',
        pow_succ, mul_neg_one, add_neg_cancel]

private theorem near (z : α) (k : ℕ) :
    (avoid z).filter (fun S => S.card = k) = Finset.powersetCard k (Finset.univ.erase z) := by
  ext S
  simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hz,hk⟩
    refine ⟨?_,hk⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hx), Finset.mem_univ _⟩
  · rintro ⟨hs,hk⟩
    exact ⟨fun hz => (Finset.notMem_erase z _) (hs hz),hk⟩

/-- At threshold k, toggling z cancels all terms except those
whose z-absent member has exactly k other labels. -/
private theorem tail (z : α) (n : ℕ) (hc : Fintype.card α = n+1) (k : ℕ) :
    (∑ S : Finset α, hit k S) = (n.choose k : ℤ) * (-1 : ℤ)^(k+1) := by
  rw [pair_at z]
  calc
    _ = ∑ S ∈ avoid z, if S.card = k then (-1 : ℤ)^(k+1) else 0 :=
      Finset.sum_congr rfl fun S h => edge z k S (Finset.mem_filter.mp h).2
    _ = _ := by
      rw [← Finset.sum_filter, near z k, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hc,
        Nat.add_sub_cancel, nsmul_eq_mul]

omit [DecidableEq α] in
private theorem common (S T : Finset α) :
    (-1 : ℤ)^(S.card + T.card) * ((min S.card T.card : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (Fintype.card α), hit k S * hit k T := by
  have h : min S.card T.card ≤ Fintype.card α :=
    (min_le_left _ _).trans (Finset.card_le_univ S)
  have cut : (Finset.range (Fintype.card α)).filter (fun k => k < min S.card T.card) =
      Finset.range (min S.card T.card) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ _k ∈ Finset.range (min S.card T.card), (-1 : ℤ)^S.card * (-1 : ℤ)^T.card := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add, mul_comm]
    _ = _ := by
      rw [← cut, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases a : k < S.card <;> by_cases b : k < T.card <;>
        simp [hit,lt_min_iff,a,b]

omit [DecidableEq α] in
private theorem square (f : Finset α → ℤ) :
    (∑ p : Finset α × Finset α, f p.1 * f p.2) = (∑ S, f S)^2 := by
  rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [Finset.mul_sum]

/-- Purely combinatorial uniform part at n+1 original labels. -/
theorem total (z : α) (n : ℕ) (hc : Fintype.card α = n+1) :
    (∑ p : Finset α × Finset α, (-1 : ℤ)^(p.1.card + p.2.card) *
        ((min p.1.card p.2.card : ℕ) : ℤ)) = ((2*n).choose n : ℤ) := by
  simp_rw [common]
  rw [Finset.sum_comm, hc, ← Nat.sum_range_choose_sq, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have sign : ((-1 : ℤ)^(k+1))^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_sq, one_pow, one_pow]
  rw [square (hit k), tail z n hc k, mul_pow, sign, mul_one, Nat.cast_pow]

end RF.T41.Uniform
