module

public import RFT41C14GenericRead

public section

/- Exactly the two complementary supports of the central theorem.
   The Fourier test is on the original 14 labels, including outputs
   OUTSIDE the chosen minor. No reference to an Active alias. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Support
open scoped Classical
open Minor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Some vector in the subspace has precisely the prescribed support. -/
@[expose] def Full (V : Submodule ℂ (ι → ℂ)) (H : Finset ι) : Prop :=
  ∃ x : V, ∀ i, x.val i ≠ 0 ↔ i ∈ H

/-- A proper zero subsum cannot support a dual vector opposite a complementary primal support. -/
@[expose] def NoPair (V : Submodule ℂ (ι → ℂ)) (w : ι → ℂ) : Prop :=
  ∀ C : Finset ι, C.Nonempty → C ≠ Finset.univ → (∑ i ∈ C, w i) = 0 →
    ¬ (Full V Cᶜ ∧ Full (dual V) C)

end Deletion.Support
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint

namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open scoped Classical

/-- Central graph weights minus one on time and one on frequency. -/
@[expose] def central : Mark → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)

/-- Time subset of a collection of graph marks. -/
@[expose] def times (C : Finset Mark) := Finset.univ.filter (fun i : Key => Sum.inl i ∈ C)
/-- Frequency subset of a collection of graph marks. -/
@[expose] def tones (C : Finset Mark) := Finset.univ.filter (fun j : Key => Sum.inr j ∈ C)

/-- No complementary Fourier support pair with equal nontrivial omitted mask sizes. -/
@[expose] def NoSupport (q : ℂ) : Prop :=
  ∀ A B : Finset Key, A.card = B.card → A.Nonempty → A ≠ Finset.univ →
    ¬ ∃ x d : Key → ℂ,
      (∀ i, x i ≠ 0 ↔ i ∉ A) ∧
      (∀ j, (∑ i : Key, q^(j.val*i.val) * x i) ≠ 0 ↔ j ∉ B) ∧
      (∀ j, d j ≠ 0 ↔ j ∈ B) ∧
      (∀ i, (∑ j : Key, q^(j.val*i.val) * d j) ≠ 0 ↔ i ∈ A)

theorem central_nonzero (s : Mark) : central s ≠ 0 := by
  cases s <;> simp [central]

theorem central_sum : (∑ s, central s) = 0 := by
  rw [Fintype.sum_sum_type]
  simp [central]

theorem time_mem (C : Finset Mark) (i : Key) :
    i ∈ times C ↔ Sum.inl i ∈ C := by simp [times]

theorem tone_mem (C : Finset Mark) (j : Key) :
    j ∈ tones C ↔ Sum.inr j ∈ C := by simp [tones]

theorem balance (C : Finset Mark) (h : (∑ s ∈ C, central s) = 0) :
    (times C).card = (tones C).card := by
  have eq : C = Finset.univ.filter (fun s => s ∈ C) := by ext; simp
  have a : (∑ s ∈ C, central s) =
      (∑ _i ∈ times C, (-1:ℂ)) + (∑ _j ∈ tones C, (1:ℂ)) := by
    calc
      _ = ∑ s ∈ Finset.univ.filter (fun s => s ∈ C), central s :=
        Finset.sum_congr eq (fun _ _ => rfl)
      _ = _ := by
        rw [Finset.sum_filter,Fintype.sum_sum_type,times,tones,Finset.sum_filter,Finset.sum_filter]
        rfl
  rw [a,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_neg,mul_one,mul_one,add_comm,← sub_eq_add_neg,sub_eq_zero] at h
  exact_mod_cast h.symm

end RF.T41.Fourteen.PhysicalLength.Nonresonant
