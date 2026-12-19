module

public import WGeoLayout

/-! # Parallel diagonals in the crossing grid -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor
namespace WalshRank.Bridge.Grid

variable {r : ℕ}

/-- Cell at step `u` on diagonal `l`, from `(shift l, 0)` if `l.1 = true` else `(0, shift l)`. -/
@[expose]
def cellOn (l : Line r) (u : Fin (spanLen l)) : Cell r :=
  if l.1 then (⟨u.val + shift l, by have := u.isLt; unfold spanLen at this; omega⟩,
               ⟨u.val, by have := u.isLt; unfold spanLen at this; omega⟩)
  else (⟨u.val, by have := u.isLt; unfold spanLen at this; omega⟩,
        ⟨u.val + shift l, by have := u.isLt; unfold spanLen at this; omega⟩)

/-- Diagonal line and step index locating grid cell `c`, inverse to `cellOn`. -/
def address (c : Cell r) : Σ l : Line r, Fin (spanLen l) :=
  if h : c.1.val ≤ c.2.val then
    ⟨(false, ⟨c.2.val - c.1.val, by omega⟩), ⟨c.1.val, by simp [spanLen,shift]; omega⟩⟩
  else
    ⟨(true, ⟨c.1.val - c.2.val - 1, by omega⟩), ⟨c.2.val, by simp [spanLen,shift]; omega⟩⟩

private theorem finAcross {n m : ℕ} {i : Fin n} {j : Fin m}
    (h : n = m) (e : i.val = j.val) : HEq i j := by
  subst m
  exact heq_of_eq (Fin.ext e)

/-- Equivalence between diagonal positions `Σ l : Line r, Fin (spanLen l)` and `Cell r`. -/
def lineCells (r : ℕ) : (Σ l : Line r, Fin (spanLen l)) ≃ Cell r where
  toFun lu := cellOn lu.1 lu.2
  invFun := address
  left_inv := by
    rintro ⟨⟨b,k⟩,i⟩
    cases b <;> unfold cellOn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [address, dite_eq_left (by simp)]
      apply Sigma.ext
      · simp [shift]
      · apply finAcross <;> simp [spanLen,shift]
    · rw [address, dite_eq_right (by simp [shift])]
      apply Sigma.ext
      · simp [shift]
      · apply finAcross <;> simp [spanLen,shift]
  right_inv := by
    intro p
    unfold address
    split <;> simp [cellOn, shift, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem sum_lines (f : Cell r → ℝ) :
    (∑ l, ∑ i, f (cellOn l i)) = ∑ c, f c := by
  simpa only [Fintype.sum_sigma, lineCells, Equiv.coe_fn_mk] using Equiv.sum_comp (lineCells r) f

theorem prod_lines (f : Cell r → ℂ) :
    (∏ l, ∏ i, f (cellOn l i)) = ∏ c, f c := by
  simpa only [Fintype.prod_sigma, lineCells, Equiv.coe_fn_mk] using Equiv.prod_comp (lineCells r) f

theorem span_total (r : ℕ) : (∑ l : Line r, (spanLen l : ℝ)) = r^2 := by
  simpa [Cell, sq] using sum_lines (r:=r) (fun _ => 1)

end WalshRank.Bridge.Grid
