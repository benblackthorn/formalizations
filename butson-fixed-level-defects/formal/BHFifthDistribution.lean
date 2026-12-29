module

public import BHFifthStatement

import BHFifthClassify
import BHFifthDecoded
import BHFifthMoments
import BHFifthChange

/-! Count labelled arrangements, then read the order classes and the exact extremum. -/

public section

namespace Butson.Fifth.Arrangement

open DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Decoder
open Equiv
local notation "Z" => ZMod 5

noncomputable section

private def number (r : ℕ) : ℕ := Nat.card {π : Normalized // Quintic.R π.val 1 = r}

private theorem split_count (r : ℕ) :
    number r = (if 145 = r then 1 else 0) + 5 * tally r := by
  classical
  let seen (π : Normalized) := Quintic.R π.val 1 = (r : ℝ)
  let e : {p : Pattern // seen (patterns p)} ≃ {π : Normalized // seen π} :=
    Equiv.subtypeEquiv patterns (fun _ => Iff.rfl)
  change Nat.card {π : Normalized // seen π} = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have normalized : ∀ k : ℕ, ((k : ℝ) = r) ↔ k = r := by simp
  have plainTest : seen (patterns (.inl ())) ↔ 145 = r := by
    unfold seen
    rw [all_zero, Orbit.fourier.2.1]
    exact_mod_cast (Iff.rfl : 145 = r ↔ 145 = r)
  have test (n : Z) (p : Shape) : seen (patterns (.inr (n,p))) ↔ value p = r := by
    unfold seen
    rw [evaluated, normalized]
  have count :
      (∑ p : Pattern, if seen (patterns p) then 1 else 0 : ℕ) =
        (if 145 = r then 1 else 0) + 5 * tally r := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    change (if seen (patterns (.inl ())) then 1 else 0) + _ = _
    simp only [test, plainTest, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, tally]
  simpa only [Finset.sum_boole, Nat.cast_id] using count

private theorem multiplicities :
    number 77 = 400 ∧ number 81 = 620 ∧ number 85 = 200 ∧ number 89 = 50 ∧
    number 113 = 25 ∧ number 145 = 1 := by
  obtain ⟨a,b,c,d,e,f⟩ := totals
  norm_num [split_count,a,b,c,d,e,f]

private theorem joint_small (r : ℕ) (hr : (r : ℝ) ≤ 89) : frequency r 69 = number r := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl Normalized)
  intro π
  refine ⟨And.left, fun e => ⟨e, ?_⟩⟩
  change Quintic.R π.val 1 = r at e
  rcases profiles π.val with ⟨k,_⟩ | ⟨k,_⟩ | ⟨_,_,k,_⟩
  · linarith
  · linarith
  · simpa using k

private theorem large_rows : frequency 113 89 = number 113 ∧ frequency 145 145 = number 145 := by
  constructor <;> apply Nat.card_congr <;> apply Equiv.subtypeEquiv (Equiv.refl Normalized) <;>
    intro π <;> simp only [Equiv.refl_apply, Nat.cast_ofNat] <;>
    rcases profiles π.val with ⟨r,s,_⟩ | ⟨r,s,_⟩ | ⟨_,r,s,_⟩ <;> constructor <;> intro k
  all_goals first | exact k.1 | exact ⟨k,s⟩ | linarith

private theorem small_orders :
    Nat.card {π : Normalized // cyclic π.val = 5} = number 145 ∧
    Nat.card {π : Normalized // cyclic π.val = 10} = number 113 := by
  constructor <;> apply Nat.card_congr <;> apply Equiv.subtypeEquiv (Equiv.refl Normalized) <;>
    intro π <;> simp only [Equiv.refl_apply, Nat.cast_ofNat] <;>
    rcases profiles π.val with ⟨r,_,k,_⟩ | ⟨r,_,k,_⟩ | ⟨_,r,_,k⟩ <;> constructor <;> intro h
  all_goals first | exact r | exact k | omega | linarith

/-- The six labelled counts and the attained bound on the defect difference. -/
theorem distribution : Distribution := by
  obtain ⟨a,b,c,d,e,f⟩ := multiplicities
  obtain ⟨u,v⟩ := large_rows
  refine ⟨cardinal, (joint_small 77 (by norm_num)).trans a,
    (joint_small 81 (by norm_num)).trans b, (joint_small 85 (by norm_num)).trans c,
    (joint_small 89 (by norm_num)).trans d, u.trans e, v.trans f, ?_, ?_⟩
  · rw [power_moments.2.1, power_moments.2.2.1]
    norm_num
  · intro π
    rcases profiles π with ⟨r,s,_⟩ | ⟨r,s,_⟩ | ⟨r,t,s,_⟩ <;> constructor <;> linarith

/-- Only the single constant arrangement and the 25 exceptional arrangements have small order. -/
theorem order_cases : OrderCases :=
  ⟨small_orders.1.trans multiplicities.2.2.2.2.2, small_orders.2.trans multiplicities.2.2.2.2.1,
    classified⟩

end

end Butson.Fifth.Arrangement
