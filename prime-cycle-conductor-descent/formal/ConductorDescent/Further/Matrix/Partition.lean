module

public import ConductorDescent.Further.Matrix.Blocks
public import ConductorDescent.Further.Matrix.Expand

/-!
# Partition into pure and mixed rows

Expand each mixed row against the first and second column blocks. If a
term is nonzero the number of its rows assigned to the left is forced.
Rows outside both specified sets are confined to the right block.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Rows in `s` use only the first block. Rows in `c` may use both blocks. -/
structure Cut (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (s c : Finset (ι ⊕ κ)) : Prop where
  disj : Disjoint c s
  left_zero : ∀ i ∉ s ∪ c, ∀ j, A i (.inl j) = 0
  right_zero : ∀ i ∈ s, ∀ j, A i (.inr j) = 0
  left : ∀ i, RowCost (i ∈ s) (A i ∘ Sum.inl)
  right : ∀ i, RowCost (i ∈ (s ∪ c)ᶜ) (A i ∘ Sum.inr)

variable {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} {s c : Finset (ι ⊕ κ)}

/-- Keep the left column block of `A` and replace the right block by zeros. -/
@[expose]
def front (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ :=
  Matrix.of fun i => Sum.elim (A i ∘ Sum.inl) (fun _ => 0)

/-- Keep the right column block of `A` and replace the left block by zeros. -/
@[expose]
def back (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ :=
  Matrix.of fun i => Sum.elim (fun _ => 0) (A i ∘ Sum.inr)

theorem Cut.expand_all (h : Cut A s c) :
    A.det = ∑ t ∈ c.powerset, (picked (front A) (back A) (s ∪ t)).det := by
  rw [← expand _ _ _ _ h.disj]
  congr 1
  ext i (j | j) <;> by_cases ic : i ∈ c
  · simp [mixed, ic, front, back]
  · by_cases is : i ∈ s
    · simp [mixed, ic, picked, is, front]
    simpa [mixed, ic, picked, is, back] using h.left_zero i (by simp [is, ic]) j
  · simp [mixed, ic, front, back]
  · by_cases is : i ∈ s
    · simpa [mixed, ic, picked, is, front] using h.right_zero i is j
    simp [mixed, ic, picked, is, back]

theorem Cut.pieces (h : Cut A s c) (t : Finset (ι ⊕ κ)) (sub : t ⊆ c)
    (nz : (picked (front A) (back A) (s ∪ t)).det ≠ 0) :
    s.card + t.card = Fintype.card ι ∧
      ∃ x y : ℤ, |x| ≤ 2 ^ s.card ∧ |y| ≤ 2 ^ (s ∪ c)ᶜ.card ∧
        (picked (front A) (back A) (s ∪ t)).det = x * y := by
  have sep : Separates (picked (front A) (back A) (s ∪ t)) (s ∪ t) := by
    constructor
    · intro i hi j
      simp [picked, hi, front, -Finset.mem_union]
    · intro i hi j
      simp [picked, hi, back, -Finset.mem_union]
  have left (i) (hi : i ∈ s ∪ t) :
      picked (front A) (back A) (s ∪ t) i ∘ Sum.inl = A i ∘ Sum.inl := by
    ext; simp [picked, hi, front, -Finset.mem_union]
  have right (i) (hi : i ∉ s ∪ t) :
      picked (front A) (back A) (s ∪ t) i ∘ Sum.inr = A i ∘ Sum.inr := by
    ext; simp [picked, hi, back, -Finset.mem_union]
  obtain ⟨size, x, y, hx, hy, eq⟩ := block_product _ _ s (s ∪ c)ᶜ sep
    (fun i hi => (left i hi).symm ▸ h.left i)
    (fun i hi => (right i hi).symm ▸ h.right i) nz
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left sub h.disj).symm] at size
  refine ⟨size, ?_⟩
  rw [← abs_mul] at eq
  rcases abs_eq_abs.mp eq with pos | neg
  · exact ⟨x, y, hx, hy, pos⟩
  exact ⟨-x, y, by simpa using hx, hy, by rw [neg_mul]; exact neg⟩

end ConductorDescent.Further.Minors
