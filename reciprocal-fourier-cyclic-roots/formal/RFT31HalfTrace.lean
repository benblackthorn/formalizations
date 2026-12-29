module

public import RFT31HalfSum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {S : Finset Label} {u ω t c : ℂ} {r d p : ℕ}
variable {v : ℕ → ℂ} {x : Label → ℂ} {k h : Label}

/-- Twelve times the difference between the target and the masked anchor sum. -/
noncomputable abbrev deficit (S : Finset Label) (r : ℕ) : ℂ :=
  12 * (26 * (r : ℂ) - ∑ k ∈ S, axis k)

/-- Thirteen times the sum of the selected parity signs away from the anchors. -/
noncomputable abbrev mark (S : Finset Label) : ℂ := 13 * ∑ k ∈ S, tilt k

theorem trace_sum (hw : IsPrimitiveRoot ω 26) (hx : pinned ω x c)
    (ht : tests ω S x r c) :
    deficit S r * c = mark S * (x 13 + c) := by
  have hcard : trials.card = 12 := by decide
  have he : (∑ k ∈ S, (12*axis k*c + 13*tilt k*(x 13+c))) = 12*(26*(r : ℂ)*c) := by
    calc
      _ = ∑ k ∈ S, ∑ j ∈ trials, transform (ω ^ expn j) x k :=
        Finset.sum_congr rfl fun k _ => (character_trace hw hx k).symm
      _ = ∑ _ ∈ trials, 26*(r : ℂ)*c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl ht
      _ = _ := by simp [hcard, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at he
  unfold deficit mark
  linear_combination -he

theorem axis_sum (S : Finset Label) :
    (∑ k ∈ S, axis k) + (if (0 : Label) ∈ S then 26 else 0) = 27*(S.card : ℂ) := by
  have hz : (∑ k ∈ S, if k = 0 then (26 : ℂ) else 0) =
      (if (0 : Label) ∈ S then 26 else 0) := by simp
  rw [← hz, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ ∈ S, (27 : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases h : k = 0 <;> norm_num [axis, h]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem deficit_ne (hS : S.Nonempty) (hU : S ≠ Finset.univ) (r : ℕ) :
    deficit S r ≠ 0 := by
  intro he
  have h1 : (26 : ℂ) * r = ∑ k ∈ S, axis k :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num : (12 : ℂ) ≠ 0))
  have hr := axis_sum S
  rw [← h1] at hr
  have hp := Finset.card_pos.mpr hS
  have hs : S ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun he => hU (Finset.Subset.antisymm (Finset.subset_univ _) he)⟩
  have ht := Finset.card_lt_card hs
  have hf : (Finset.univ : Finset Label).card = 26 := by simp [Label, ZMod.card]
  rw [hf] at ht
  split at hr <;> norm_cast at hr <;> omega

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
