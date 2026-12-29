module

public import BHP7Edges
public import BHP7Modes

public section

/-! Restore the original ordered matrix from one diagonal slot
per vertex and two distinct sign slots per unordered edge. -/

noncomputable section
namespace Butson.EightGap

variable {U E J : Type} [Fintype E] [LinearOrder J] (B : U → Matrix E E ℂ)

/-- A fixed vector at each diagonal and a pair of signed modes at each unordered edge. -/
abbrev DataPair (J : Type) [LinearOrder J] :=
  (J → mode B 1) × (Edge J → mode B 1 × mode B (-1))

/-- Extract the diagonal fixed vectors and the two modes of every off-diagonal pair. -/
@[expose] def takePair (X : joint B J) : DataPair B J :=
  (fun a => diagMode B X a, fun p => edgeModes B X p.val.1 p.val.2)

/-- Reconstruct the oriented blocks by taking half-sums and half-differences. -/
def fill (P : DataPair B J) (a b : J) : E → ℂ :=
  Sum.elim (fun a => (P.1 a).val)
    (Sum.elim
      (fun p => (2 : ℂ)⁻¹ • ((P.2 p).1.val + (P.2 p).2.val))
      (fun p => (2 : ℂ)⁻¹ • ((P.2 p).1.val - (P.2 p).2.val))) (locate a b)

theorem fill_diag (P : DataPair B J) (a : J) :
    fill B P a a = (P.1 a).val := by rw [fill, diag_at]; rfl

theorem fill_up (P : DataPair B J) (a b : J) (l : a < b) :
    fill B P a b = (2 : ℂ)⁻¹ •
      ((P.2 ⟨(a,b),l⟩).1.val + (P.2 ⟨(a,b),l⟩).2.val) := by
  have h : locate a b = .inr (.inl ⟨(a,b),l⟩) := upper_at (⟨(a,b),l⟩ : Edge J)
  rw [fill, h]; rfl

theorem fill_down (P : DataPair B J) (a b : J) (l : a < b) :
    fill B P b a = (2 : ℂ)⁻¹ •
      ((P.2 ⟨(a,b),l⟩).1.val - (P.2 ⟨(a,b),l⟩).2.val) := by
  have h : locate b a = .inr (.inr ⟨(a,b),l⟩) := lower_at (⟨(a,b),l⟩ : Edge J)
  rw [fill, h]; rfl

/-- Recover an array satisfying the interchange equations from its independent modes. -/
@[expose] def restore (P : DataPair B J) : joint B J := by
  refine ⟨fill B P, ?_⟩
  intro a b u
  rcases lt_trichotomy a b with lt | eq | gt
  · rw [fill_down B P a b lt, fill_up B P a b lt, Matrix.mulVec_smul,
      Matrix.mulVec_sub, plus, minus, sub_neg_eq_add]
  · subst b
    rw [fill_diag, plus]
  · rw [fill_up B P b a gt, fill_down B P b a gt, Matrix.mulVec_smul,
      Matrix.mulVec_add, plus, minus, sub_eq_add_neg]

end Butson.EightGap
end
