module

public import Cyc22EraseSplitMoment
import Mathlib.Algebra.Field.ZMod

public section

/- Exact distinct-key Vandermonde cancellation by deleting one
   non-target node. No determinant choice is required, and no
   multiplicity is dropped when the coordinates are shifted. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
open Dyad

variable {a : F → F}

private theorem isolate (inj : Function.Injective a) (i : F)
    (R : Finset F) (out : i ∉ R) (w : F → F)
    (zero : ∀ k : ℕ, k ≤ R.card → (∑ x ∈ insert i R, w x * (a x)^k) = 0) :
    w i = 0 := by
  induction R using Finset.induction_on generalizing w with
  | empty => simpa using zero 0 (Nat.zero_le _)
  | @insert j R hj ih =>
    have ne : i ≠ j := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    have miss : i ∉ R := fun h => out (Finset.mem_insert.mpr (Or.inr h))
    let v (x : F) := (a x - a j) * w x
    have low (k : ℕ) (hk : k ≤ R.card) :
        (∑ x ∈ insert i R, v x * (a x)^k) = 0 := by
      have e : insert i (insert j R) = insert j (insert i R) := by
        ext x
        simp only [Finset.mem_insert]
        exact or_left_comm
      have off : j ∉ insert i R := by simp [Ne.symm ne,hj]
      have z₀ := zero k (by
        rw [Finset.card_insert_of_notMem hj]
        exact Nat.le_trans hk (Nat.le_succ _))
      have z₁ := zero (k+1) (by rw [Finset.card_insert_of_notMem hj]; exact Nat.succ_le_succ hk)
      calc
        _ = ∑ x ∈ insert i (insert j R), v x * (a x)^k := by
          rw [e,Finset.sum_insert off]
          simp [v]
        _ = (∑ x ∈ insert i (insert j R), w x * (a x)^(k+1)) -
            a j * (∑ x ∈ insert i (insert j R), w x * (a x)^k) := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          unfold v
          rw [pow_succ]
          ring
        _ = 0 := by rw [z₀,z₁,mul_zero,sub_zero]
    have v0 : (a i-a j) * w i = 0 := ih miss v low
    exact (mul_eq_zero.mp v0).resolve_left (sub_ne_zero.mpr (fun h => ne (inj h)))

theorem vandermonde (S : Finset F) (inj : Function.Injective a) (w : F → F)
    (zero : ∀ k : ℕ, k < S.card → (∑ x ∈ S, w x * (a x)^k) = 0) :
    ∀ x ∈ S, w x = 0 := by
  intro x hx
  refine isolate inj x (S.erase x) (by simp) w ?_
  intro k hk
  have e := Finset.card_erase_add_one hx
  rw [Finset.insert_erase hx]
  exact zero k (by linarith only [hk,e])

/-- Moment of the sampled coordinates on the negative set. -/
@[expose] def mu (N : Finset F) (a : F → F) (k : ℕ) := ∑ x ∈ N, (a x)^k

theorem five (N : Finset F) (inj : Function.Injective a) (size : N.card = 5)
    (u : F) (step : ∀ k : ℕ, k < 5 → mu N a (k+1) = u * mu N a k) : False := by
  have collapse : ∀ x ∈ N, a x - u = 0 := by
    refine vandermonde N inj (fun x => a x - u) ?_
    intro k hk
    calc
      _ = mu N a (k+1) - u * mu N a k := by
        unfold mu
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_succ]
        ring
      _ = 0 := sub_eq_zero.mpr (step k (by linarith only [hk,size]))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < N.card by linarith only [size])
  have sub : N ⊆ {x} := by
    intro y hy
    exact Finset.mem_singleton.mpr
      (inj ((sub_eq_zero.mp (collapse y hy)).trans (sub_eq_zero.mp (collapse x hx)).symm))
  have cap := Finset.card_le_card sub
  rw [Finset.card_singleton] at cap
  linarith only [size,cap]

theorem four (N : Finset F) (inj : Function.Injective a) (size : N.card = 4)
    (m : F) (away : ∀ j ∈ N, a j ≠ 0 ∧ a j ≠ m)
    (step : ∀ k : ℕ, k < 4 → mu N a (k+2) = m * mu N a (k+1)) : False := by
  have collapse : ∀ x ∈ N, a x * (a x - m) = 0 := by
    refine vandermonde N inj (fun x => a x * (a x - m)) ?_
    intro k hk
    calc
      _ = mu N a (k+2) - m * mu N a (k+1) := by
        unfold mu
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_add,pow_add]
        ring
      _ = 0 := sub_eq_zero.mpr (step k (by linarith only [hk,size]))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < N.card by linarith only [size])
  obtain ⟨nz,ne⟩ := away x hx
  exact mul_ne_zero nz (sub_ne_zero.mpr ne) (collapse x hx)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
