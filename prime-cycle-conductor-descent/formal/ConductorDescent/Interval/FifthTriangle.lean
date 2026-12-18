module

public import ConductorDescent.Interval.SignedDirections

/-!
# Equalities in a triangle of pentagons

After taking fifth powers each block has a single value. When five is
the least prime divisor of the alphabet order, at most two off-diagonal
directions have a given power ratio unless the ratio is one and all
three powers coincide.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Layout

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {h : ℂ}
variable (L : Layout k A)

/-- Each of the three labelled blocks has length five. -/
@[expose]
def Pentagons : Prop := ∀ i, sizes L.p L.q i = 5

theorem pentagons (n : Fintype.card G = 16) (s : L.s = 1) : L.Pentagons := by
  have t := L.shape
  unfold Shape at t
  intro i
  fin_cases i <;> simp [sizes] <;> omega

/-- Every block has the same label after taking the given power. -/
@[expose]
def Flat (m : ℕ) : Prop := ∀ i j, L.label i ^ m = L.label j ^ m

/-- Directions between distinct blocks with a given power ratio. -/
@[expose]
noncomputable def sides (m : ℕ) (h : ℂ) : Finset (Fin 3 × Fin 3) :=
  (directions m L.label h).filter fun e => e.1 ≠ e.2

theorem sides_mem (i j : Fin 3) : (i,j) ∈ L.sides m h ↔
    L.label i ^ m / L.label j ^ m = h ∧ i ≠ j := by
  simp [sides,directions]

theorem sides_six (m : ℕ) (h : ℂ) : (L.sides m h).card ≤ 6 := by
  refine le_trans (b := (univ : Finset (Fin 3)).offDiag.card) (card_le_card ?_) (by decide)
  rintro ⟨i,j⟩ e
  simpa only [mem_offDiag,mem_univ,true_and] using (L.sides_mem i j).mp e |>.2

theorem sides_two (hk : 0 < k) (good : NontrivialRatio h) :
    (L.sides m h).card ≤ 2 :=
  (card_filter_le _ _).trans (triangle_directions _ (L.nz hk) good)

theorem sides_empty (hk : 0 < k) (flat : L.Flat m) (ne : h ≠ 1) :
    (L.sides m h).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ e
  have f := ((L.sides_mem i j).mp e).1
  rw [flat i j,div_self (pow_ne_zero _ (L.nz hk j))] at f
  exact ne f.symm

private theorem vary (a : Fin 3 → ℂ) (v : ¬∀ i j, a i = a j) :
    ((univ ×ˢ univ).filter fun e : Fin 3 × Fin 3 => a e.1 = a e.2 ∧ e.1 ≠ e.2).card ≤ 2 := by
  have no (x : a 0 = a 1) (y : a 1 = a 2) : False := by
    apply v
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,y]
  rw [card_filter,sum_product]
  simp only [Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
  by_cases x : a 0 = a 1
  · have y : a 1 ≠ a 2 := no x
    simp [x,y,Ne.symm y]
  by_cases y : a 1 = a 2
  · have z : a 0 ≠ a 2 := fun e => x (e.trans y.symm)
    simp [y,z,Ne.symm z]
  simp [x,y,Ne.symm x,Ne.symm y]
  split_ifs <;> omega

theorem sides_one (hk : 0 < k) (v : ¬L.Flat m) :
    (L.sides m 1).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (vary (fun i => L.label i ^ m) v)
  rintro ⟨i,j⟩ e
  obtain ⟨eq,ne⟩ := (L.sides_mem i j).mp e
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,
    (div_eq_one_iff_eq (pow_ne_zero _ (L.nz hk j))).mp eq,ne⟩

end ConductorDescent.Interval.SignedEven.Layout
