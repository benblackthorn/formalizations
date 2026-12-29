module

public import BHP7SingleRows

public section

/-! Positive single lane only. The 21 pivot, 21 middle, and 36
original Schur rows require 126 + 84 + 144 separate chunk equalities. -/
noncomputable section
namespace Butson.EightGap.Spin.Digits.Six.SinglePlus

open Butson.EightGap.Spin.Digits.Six.SingleRows

variable {I : Type}

/-- Compare the 21 entries of one angular pivot row in consecutive blocks. -/
abbrev chunks21 (L R : I → Fin 21 → Octic) (i : I) : Prop :=
  RowCheck.chunk L R i 0 4 = true ∧
  RowCheck.chunk L R i 4 4 = true ∧
  RowCheck.chunk L R i 8 4 = true ∧
  RowCheck.chunk L R i 12 4 = true ∧
  RowCheck.chunk L R i 16 4 = true ∧
  RowCheck.chunk L R i 20 1 = true

/-- Compare the fifteen entries of one angular free-column row in consecutive blocks. -/
abbrev chunks15 (L R : I → Fin 15 → Octic) (i : I) : Prop :=
  RowCheck.chunk L R i 0 4 = true ∧
  RowCheck.chunk L R i 4 4 = true ∧
  RowCheck.chunk L R i 8 4 = true ∧
  RowCheck.chunk L R i 12 3 = true

theorem cover21 (L R : I → Fin 21 → Octic) (i : I) (h : chunks21 L R i) :
    RowCheck.Prefix L R i 21 := by
  rcases h with ⟨a, b, c, d, e, f⟩
  have h4 := RowCheck.extend L R i 0 4 (RowCheck.start L R i) a
  have h8 := RowCheck.extend L R i 4 4 h4 b
  have h12 := RowCheck.extend L R i 8 4 h8 c
  have h16 := RowCheck.extend L R i 12 4 h12 d
  have h20 := RowCheck.extend L R i 16 4 h16 e
  exact RowCheck.extend L R i 20 1 h20 f

theorem cover15 (L R : I → Fin 15 → Octic) (i : I) (h : chunks15 L R i) :
    RowCheck.Prefix L R i 15 := by
  rcases h with ⟨a, b, c, d⟩
  have h4 := RowCheck.extend L R i 0 4 (RowCheck.start L R i) a
  have h8 := RowCheck.extend L R i 4 4 h4 b
  have h12 := RowCheck.extend L R i 8 4 h8 c
  exact RowCheck.extend L R i 12 3 h12 d

variable (e : (Fin 21 ⊕ Fin 15) ≃ Cell) (ρ : Fin 21 → Cell)
    (N : Matrix (Fin 21) (Fin 21) Octic) (T : Matrix (Fin 21) (Fin 15) Octic)

/-- Test one inverse-product row against the corresponding row of `24I`. -/
abbrev pivotRow (i : Fin 21) : Prop :=
  chunks21 (pivotL true e ρ N) (pivotR (r := 21) 24) i

/-- Test the fifteen free-column coefficients on the selected rows. -/
abbrev middleRow (i : Fin 21) : Prop :=
  chunks15 (middleL true e ρ N) (fun i j => T i j) i

/-- Test the fifteen reconstructed free columns on an arbitrary row. -/
abbrev schurRow (x : Cell) : Prop :=
  chunks15 (schurL true e 24) (schurR true e T) x

/-- Convert the three sets of angular row checks to exact pivot identities. -/
def ticket (hp : ∀ i, pivotRow e ρ N i)
    (hm : ∀ i, middleRow e ρ N T i) (hs : ∀ x, schurRow e T x) :
    SingleTicket true 21 15 24 :=
  fromRows true 24 e ρ N T
    (fun i => cover21 (pivotL true e ρ N) (pivotR (r := 21) 24) i (hp i))
    (fun i => cover15 (middleL true e ρ N) (fun a j => T a j) i (hm i))
    (fun x => cover15 (schurL true e 24) (schurR true e T) x (hs x))

end Butson.EightGap.Spin.Digits.Six.SinglePlus
end
