module

public import RFT21CapBaseInterface
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

/- Deletion and contraction with the original alternating sign.
   The dimension-zero sum is dealt with before any Pascal step. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap

open scoped BigOperators

variable {ι : Type} [DecidableEq ι]

theorem alternate (S : Finset ι) (hs : S.Nonempty) :
    (∑ J ∈ S.powerset, (-1 : ℤ)^J.card) = 0 := by
  obtain ⟨e,he⟩ := hs
  have absent : e ∉ S.erase e := by simp
  rw [← Finset.insert_erase he,Finset.sum_powerset_insert absent,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro J hJ
  have no : e ∉ J := fun hj => absent ((Finset.mem_powerset.mp hJ) hj)
  rw [Finset.card_insert_of_notMem no,pow_succ]
  ring

variable (N : ℕ) {ρ : Finset ι → ℕ}

theorem raw_zero (h : Marginal ρ) (A S : Finset ι) (hs : S.Nonempty)
    (hz : dim ρ A S = 0) : raw N ρ A S = 0 := by
  unfold dim at hz
  calc
    _ = (∑ J ∈ S.powerset, (-1 : ℤ)^J.card) * ((N : ℤ) - (ρ A : ℤ)) := by
      rw [raw,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro J hJ
      have u := h.mono (grow A J)
      have v := h.mono (grow_right A (Finset.mem_powerset.mp hJ))
      rw [show ρ (A ∪ J) = ρ A from
        le_antisymm (v.trans (Nat.sub_eq_zero_iff_le.mp hz)) u]
    _ = 0 := by rw [alternate S hs,zero_mul]

theorem raw_split (ρ : Finset ι → ℕ) (A S : Finset ι) (e : ι) (he : e ∉ S) :
    raw N ρ A (insert e S) = raw N ρ A S - raw N ρ (insert e A) S := by
  rw [sub_eq_add_neg]
  unfold raw
  rw [Finset.sum_powerset_insert he,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  have no : e ∉ J := fun hj => he ((Finset.mem_powerset.mp hJ) hj)
  rw [Finset.card_insert_of_notMem no,add_right,add_left,pow_succ]
  ring

theorem raw_flat (ρ : Finset ι → ℕ) (A S : Finset ι) (e : ι) (he : e ∉ S)
    (hs : S.Nonempty) (c : ℕ)
    (flat : ∀ J ⊆ S, ρ (insert e (A ∪ J)) = ρ (A ∪ J) + c) :
    raw N ρ A (insert e S) = 0 := by
  rw [raw_split N ρ A S e he]
  unfold raw
  rw [← Finset.sum_sub_distrib]
  calc
    _ = (∑ J ∈ S.powerset, (-1 : ℤ)^J.card) * (c : ℤ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [add_left,flat J (Finset.mem_powerset.mp hJ),Nat.cast_add]
      ring
    _ = 0 := by rw [alternate S hs,zero_mul]

theorem singleton (h : Marginal ρ) (A : Finset ι) (e : ι) :
    conclusion N ρ A (insert e ∅) := by
  have z (B : Finset ι) : raw N ρ B ∅ = (N : ℤ) - (ρ B : ℤ) := by simp [raw]
  have hb := h.mono (Finset.subset_insert e A)
  have d : dim ρ A (insert e ∅) = ρ (insert e A) - ρ A := by
    rw [dim,add_right,Finset.union_empty]
  have read : raw N ρ A (insert e ∅) = (dim ρ A (insert e ∅) : ℤ) := by
    rw [raw_split N ρ A ∅ e (by simp),z,z,d,Nat.cast_sub hb]
    ring
  have cases_d : dim ρ A (insert e ∅) = 0 ∨ dim ρ A (insert e ∅) = 1 := by
    apply Nat.le_one_iff_eq_zero_or_eq_one.mp
    simpa using dim_le h A (insert e ∅)
  unfold conclusion signed
  rw [read]
  rcases cases_d with u | u <;> rw [u] <;> simp [bound]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Cap
end
