module

public import RFT21DeletionIso
public import RFT21NegativeAvoid
public import RFT21DeletionWeightsInterface
public import RFT21NegativeHeavy

public section

/- Original N, χ, o and the actual opposite sign. The nonempty
   frequency-only case is proved, not dropped in a mixed-mark test. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Pencil Deletion
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem only_frequency (H : Finset (Label G)) (any : H.Nonempty)
    (none : ¬∃ g : G, Sum.inl g ∈ H) : (∑ i ∈ H, central G i) ≠ 0 := by
  let J := Finset.univ.filter (fun χ : AddChar G ℂ => Sum.inr χ ∈ H)
  have hit : J.Nonempty := by
    obtain ⟨l,hl⟩ := any
    cases l with
    | inl g => exact (none ⟨g,hl⟩).elim
    | inr χ => exact ⟨χ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  have mass : (∑ i ∈ H, central G i) = ∑ χ ∈ J, idealPowers G χ := by
    have filt : H = Finset.univ.filter (fun i => i ∈ H) := by ext; simp
    rw [filt,Finset.sum_filter,Fintype.sum_sum_type]
    have zero : (∑ g : G, if Sum.inl g ∈ H then central G (.inl g) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right fun h => none ⟨g,h⟩
    rw [zero,zero_add]
    unfold J
    rw [Finset.sum_filter]; rfl
  rw [mass,ideal_one,weight_read,Complex.ofReal_one]
  have jp : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast (show 1 ≤ J.card from Finset.card_pos.mpr hit)
  have nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  intro z
  by_cases h : (0 : AddChar G ℂ) ∈ J
  · rw [ite_eq_left h,mul_one] at z
    have zz : (J.card : ℝ) * ((Fintype.card G : ℝ) + 1) - Fintype.card G = 0 := by
      exact_mod_cast z
    nlinarith only [zz,jp,nn,mul_le_mul_of_nonneg_right jp nn]
  · rw [ite_eq_right h,sub_zero] at z
    have zz : (J.card : ℝ) * ((Fintype.card G : ℝ) + 1) = 0 := by
      exact_mod_cast z
    nlinarith only [zz,jp,nn,mul_le_mul_of_nonneg_right jp nn]

theorem central_admissible : Admissible (central G) := by
  refine check_away (origin G) _ (central_total G) ?_
  intro H any away
  by_cases hit : ∃ g : G, Sum.inl g ∈ H
  · have eq : central G = charges G 1 := by
      unfold central charges
      rw [ideal_one]
    rw [eq]
    exact heavy_nonzero G (r:=1) ⟨by norm_num,by rw [mul_one]; linarith⟩ H hit away
  · exact only_frequency G H any hit

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
