module

public import RFT41C14BoundaryAxisKernel

public section

/- Every subset J occurs exactly once at (A,B) = (times J,tones J).
   The complement on the second Fourier index is AFTER this split.
   In particular the sign uses |A|, not an inferred width parity. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open RF.T41.Fourteen.PhysicalLength.Chirp
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped Classical

variable (q : ℂ) (J : Finset Mark)

/-- Set of marks obtained by joining the two masks. -/
def shoreJoin (p : Mask × Mask) : Finset Mark :=
  Finset.univ.filter (Sum.elim (fun i => i ∈ p.1) (fun j => j ∈ p.2))

/-- Bijection from sets of marks to pairs of time and frequency masks. -/
def shoreSplit : Finset Mark ≃ (Mask × Mask) where
  toFun J := (times J,tones J)
  invFun := shoreJoin
  left_inv J := by
    ext i
    cases i <;> simp [shoreJoin,time_mem,tone_mem]
  right_inv p := by
    apply Prod.ext
    · ext i; simp [time_mem,shoreJoin]
    · ext j; simp [tone_mem,shoreJoin]

theorem split_card : J.card = (times J).card + (tones J).card := by
  have count {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
      (∑ i : α, if i ∈ S then (1:ℕ) else 0) = S.card := by
    have eq : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter,eq]
    simp
  rw [← count J,← count (times J),← count (tones J),Fintype.sum_sum_type]
  simp only [time_mem,tone_mem]

/-- Signed dimension contribution from time size and restricted Fourier rank. -/
@[expose] def charge (p : Mask × Mask) : ℤ :=
  (-1 : ℤ)^(p.1.card + p.2.card) *
    (14 - (p.1.card:ℤ) - ((square q p.2 (p.1ᶜ)).rank:ℤ))

theorem entry_read :
    (-1 : ℤ)^J.card * (14 -
      (Module.finrank ℂ (Submodule.span ℂ ((literal14 q) '' (↑J : Set Mark))) : ℤ)) =
    charge q (shoreSplit J) := by
  rw [span_count,split_card,Nat.cast_add,charge]
  change (-1:ℤ)^((times J).card+(tones J).card) * (14 -
      (((times J).card:ℤ) + ((square q (tones J) ((times J)ᶜ)).rank:ℤ))) =
    (-1:ℤ)^((times J).card+(tones J).card) * (14 -
      ((times J).card:ℤ) - ((square q (tones J) ((times J)ᶜ)).rank:ℤ))
  ring

theorem table : sum14 q = ∑ p : Mask × Mask, charge q p := by
  unfold sum14
  exact Fintype.sum_equiv shoreSplit _ _ (entry_read q)

theorem indexed (U V : Mask) (u : ↥U) (v : ↥V) :
    square q U V u v = q^(u.val.val*v.val.val) := rfl

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
