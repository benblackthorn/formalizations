module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

public section

/- A prefix A and free labels S. The offset N stays fixed throughout
   deletion and contraction. No simplicity assumption on the labels. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap

open scoped BigOperators

variable {ι : Type} [DecidableEq ι]

/-- Monotone rank with unit increments and closure preserved under enlargement. -/
structure Marginal (ρ : Finset ι → ℕ) : Prop where
  mono : ∀ {A B : Finset ι}, A ⊆ B → ρ A ≤ ρ B
  step : ∀ (e : ι) (A : Finset ι), ρ (insert e A) ≤ ρ A + 1
  closed : ∀ {e : ι} {A B : Finset ι}, A ⊆ B →
    ρ (insert e A) = ρ A → ρ (insert e B) = ρ B

/-- Rank gained by adjoining the second set to the first. -/
@[expose] def dim (ρ : Finset ι → ℕ) (A S : Finset ι) := ρ (A ∪ S) - ρ A

/-- Alternating sum of rank deficits over subsets of the added labels. -/
@[expose] def raw (N : ℕ) (ρ : Finset ι → ℕ) (A S : Finset ι) : ℤ :=
  ∑ J ∈ S.powerset, (-1 : ℤ)^J.card * ((N : ℤ) - (ρ (A ∪ J) : ℤ))

/-- Alternating rank sum with the sign fixed by the rank gain. -/
@[expose] def signed (N : ℕ) (ρ : Finset ι → ℕ) (A S : Finset ι) : ℤ :=
  (-1 : ℤ)^(dim ρ A S + 1) * raw N ρ A S

/-- Binomial bound for positive rank gain, set to zero at rank zero. -/
@[expose] def bound (m d : ℕ) : ℤ := if d = 0 then 0 else (Nat.choose (m-2) (d-1) : ℤ)

/-- Every subset gains rank up to the smaller of its size and the total gain. -/
@[expose] def uniform (ρ : Finset ι → ℕ) (A S : Finset ι) : Prop :=
  ∀ J ⊆ S, ρ (A ∪ J) = ρ A + min (dim ρ A S) J.card

/-- Nonnegativity and the binomial bound, with equality for uniform rank. -/
@[expose] def conclusion (N : ℕ) (ρ : Finset ι → ℕ) (A S : Finset ι) : Prop :=
  0 ≤ signed N ρ A S ∧ signed N ρ A S ≤ bound S.card (dim ρ A S) ∧
    (uniform ρ A S → signed N ρ A S = bound S.card (dim ρ A S))

theorem grow (A S : Finset ι) : A ⊆ A ∪ S :=
  fun _ ha => Finset.mem_union.mpr (Or.inl ha)

theorem grow_right (A : Finset ι) {J S : Finset ι} (h : J ⊆ S) : A ∪ J ⊆ A ∪ S := by
  intro i hi
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hi with ha | hj
  · exact Or.inl ha
  · exact Or.inr (h hj)

theorem add_right (e : ι) (A S : Finset ι) : A ∪ insert e S = insert e (A ∪ S) := by
  ext i
  simp

theorem add_left (e : ι) (A S : Finset ι) : insert e A ∪ S = insert e (A ∪ S) := by
  ext i
  simp

theorem bound_nonneg (m d : ℕ) : 0 ≤ bound m d := by
  unfold bound
  split
  · exact le_rfl
  · exact Int.natCast_nonneg _

theorem bound_full {k : ℕ} (hk : 0 < k) : bound (k+1) (k+1) = 0 := by
  cases k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k =>
    rw [bound, ite_eq_right (Nat.succ_ne_zero _)]
    change ((Nat.choose k (k+1) : ℕ) : ℤ) = 0
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero]

theorem pascal {k d : ℕ} (hd : 0 < d) (hk : d ≤ k) :
    bound (k+1) d = bound k d + bound k (d-1) := by
  cases d with
  | zero => exact (Nat.not_lt_zero 0 hd).elim
  | succ d =>
    cases d with
    | zero => simp [bound]
    | succ d =>
      cases k with
      | zero => exact (Nat.not_lt_zero (d+1) hk).elim
      | succ k =>
        cases k with
        | zero =>
          have no : d+1 ≤ 0 := Nat.le_of_succ_le_succ hk
          exact (Nat.not_lt_zero d no).elim
        | succ a =>
          change (Nat.choose (a+1) (d+1) : ℤ) =
            (Nat.choose a (d+1) : ℤ) + (Nat.choose a d : ℤ)
          rw [Nat.choose_succ_succ,Nat.cast_add,add_comm]

variable {ρ : Finset ι → ℕ}

theorem unit_of_ne (h : Marginal ρ) (e : ι) (A : Finset ι)
    (ne : ρ (insert e A) ≠ ρ A) : ρ (insert e A) = ρ A + 1 := by
  have base := h.mono (Finset.subset_insert e A)
  exact le_antisymm (h.step e A) (Nat.succ_le_of_lt (lt_of_le_of_ne base (Ne.symm ne)))

theorem dim_le (h : Marginal ρ) (A S : Finset ι) : dim ρ A S ≤ S.card := by
  unfold dim
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [add_right,Finset.card_insert_of_notMem he]
    apply Nat.sub_le_iff_le_add.mpr
    calc
      _ ≤ ρ (A ∪ S) + 1 := h.step e (A ∪ S)
      _ ≤ S.card + ρ A + 1 := Nat.add_le_add_right (Nat.sub_le_iff_le_add.mp ih) 1
      _ = (S.card+1) + ρ A := Nat.add_right_comm _ _ _

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
