module

public import RFT21NegativeTransfer
public import Mathlib.Data.Finset.Empty

public section

/- Arithmetic only on H, the selected heavy set. Presence of at least
   one time and absence of the time anchor are separate hypotheses. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem heavy_nonzero {r : ℝ}
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (H : Finset (Label G)) (hit : ∃ g : G, Sum.inl g ∈ H) (away : Sum.inl (0 : G) ∉ H) :
    (∑ l ∈ H, charges G r l) ≠ 0 := by
  let I := Finset.univ.filter (fun g : G => Sum.inl g ∈ H)
  let J := Finset.univ.filter (fun χ : AddChar G ℂ => Sum.inr χ ∈ H)
  have balance : (∑ l ∈ H, charges G r l) =
      -(Fintype.card G : ℂ) * (I.card : ℂ) + ∑ χ ∈ J, negativePowers G r χ := by
    have a : (∑ _g ∈ I, -(Fintype.card G : ℂ)) = -(Fintype.card G : ℂ) * (I.card : ℂ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    have b : (∑ l ∈ H, charges G r l) =
        ∑ l ∈ Finset.univ.filter (fun l => l ∈ H), charges G r l := by
      exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    rw [b,← a,Finset.sum_filter,Fintype.sum_sum_type]
    dsimp only [I,J]
    rw [Finset.sum_filter,Finset.sum_filter]; rfl
  have ip : 0 < I.card := by
    obtain ⟨g,hg⟩ := hit
    exact Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ g,hg⟩⟩
  have lt : I.card < Fintype.card G := by
    have u : I ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro reverse
      exact away (Finset.mem_filter.mp (reverse (Finset.mem_univ (0 : G)))).2
    simpa only [Finset.card_univ] using Finset.card_lt_card u
  have nz : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_trans ip lt))
  intro zero
  rw [balance,neg_mul,add_comm,← sub_eq_add_neg,sub_eq_zero] at zero
  by_cases full : J = Finset.univ
  · rw [full,weight_read,Finset.card_univ,AddChar.card_eq,ite_eq_left (Finset.mem_univ _)] at zero
    have u : (Fintype.card G : ℂ) * (Fintype.card G : ℂ) =
        (Fintype.card G : ℂ) * (I.card : ℂ) := by
      rw [← zero]
      ring
    have bad : Fintype.card G = I.card := by exact_mod_cast (mul_left_cancel₀ nz u)
    exact (ne_of_lt lt) bad.symm
  · by_cases empty : J = ∅
    · rw [empty,Finset.sum_empty] at zero
      have ne : (I.card : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ip)
      exact (mul_ne_zero nz ne) zero.symm
    · exact negative_avoids G h _ (Finset.ne_empty_iff_nonempty.mp empty) full _ ip lt zero

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
