module

public import BHT10PrimeTotal
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- No quotient of the physical row data. The two free strips are read
   at the original zero row and zero key in each of the two row bits. -/
noncomputable section

namespace BHT10.Fourier

/-- Real zero-column values and first-row increments at the nonzero columns. -/
abbrev Rim (p : ℕ) := (ZMod p → ℝ) × ({j : ZMod p // j ≠ 0} → ℝ)

variable {p : ℕ}

/-- Extract the zero column and the changes along the zero row. -/
def edges (P : Sheet p) : Rim p :=
  (fun a => P a 0, fun j => P 0 j.val - P 0 0)

/-- Fill in the missing increment at column zero by zero. -/
def margin (v : Rim p) (j : ZMod p) : ℝ :=
  if h : j = 0 then 0 else v.2 ⟨j,h⟩

/-- Recover an additive real array from its margins. -/
def draw (v : Rim p) : Sheet p := fun a j => v.1 a + margin v j

theorem draw_strip (v : Rim p) : strip (draw v) := by
  intro a j
  simp [draw, margin]

theorem edges_draw (v : Rim p) : edges (draw v) = v := by
  apply Prod.ext
  · funext a
    simp [edges, draw, margin]
  · funext j
    simp [edges, draw, margin, j.property]

theorem draw_edges {P : Sheet p} (h : strip P) : draw (edges P) = P := by
  funext a j
  by_cases z : j = 0
  · subst j
    simp [draw, edges, margin]
  · simpa only [draw, edges, margin, dite_eq_right z] using (h a j).symm

/-- Select the margin of a prescribed row block. -/
def selected (v : Rim p × Rim p) (s : Bool) : Rim p := if s then v.2 else v.1

variable [Fact p.Prime]

/-- Read both additive sum-array margins from a real velocity matrix. -/
def both (X : Grid p) : Rim p × Rim p := (edges (sums X false), edges (sums X true))

/-- Halve the reindexed sums and repeat them on both column blocks. -/
def board (v : Rim p × Rim p) : Grid p := Matrix.of fun i c =>
  draw (selected v i.1) i.2 (key i.1 c.2) / 2

theorem sums_board (v : Rim p × Rim p) (s : Bool) :
    sums (board v) s = draw (selected v s) := by
  funext a j
  simp only [sums, board, Matrix.of_apply, key_twice]
  ring

theorem board_plus (v : Rim p × Rim p) : board v ∈ plus p := by
  apply (plus_iff _).mpr
  constructor
  · intro i j
    rfl
  · intro s
    rw [sums_board]
    exact draw_strip _

theorem both_board (v : Rim p × Rim p) : both (board v) = v := by
  apply Prod.ext <;> simp [both, sums_board, edges_draw, selected]

theorem board_both {X : Grid p} (h : X ∈ plus p) : board (both X) = X := by
  obtain ⟨he, hs⟩ := (plus_iff X).mp h
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,j⟩
  have e : selected (both X) s = edges (sums X s) := by cases s <;> rfl
  change draw (selected (both X) s) a (key s j) / 2 = X (s,a) (t,j)
  rw [e, draw_edges (hs s)]
  unfold sums
  rw [key_twice]
  cases t <;> rw [he (s,a) j] <;> ring

omit [Fact (Nat.Prime p)] in
private theorem edges_add (X Y : Grid p) (s : Bool) :
    edges (sums (X+Y) s) = edges (sums X s) + edges (sums Y s) := by
  apply Prod.ext <;> funext i <;> simp [edges, sums] <;> ring

omit [Fact (Nat.Prime p)] in
private theorem edges_scale (t : ℝ) (X : Grid p) (s : Bool) :
    edges (sums (t • X) s) = t • edges (sums X s) := by
  apply Prod.ext <;> funext i <;> simp [edges, sums, smul_eq_mul] <;> ring

/-- Parametrize the column-symmetric tangent space by the two real margins. -/
def plusChart (p : ℕ) [Fact p.Prime] : plus p ≃ₗ[ℝ] (Rim p × Rim p) where
  toFun X := both X.val
  invFun v := ⟨board v, board_plus v⟩
  left_inv X := Subtype.ext (board_both X.property)
  right_inv := both_board
  map_add' X Y := Prod.ext (edges_add X.val Y.val false) (edges_add X.val Y.val true)
  map_smul' t X := Prod.ext (edges_scale t X.val false) (edges_scale t X.val true)

theorem rim_finrank (p : ℕ) [Fact p.Prime] : Module.finrank ℝ (Rim p) = 2*p-1 := by
  have h := Fintype.card_subtype_compl (fun j : ZMod p => j = 0)
  rw [ZMod.card, Fintype.card_subtype_eq] at h
  have hc : Fintype.card {j : ZMod p // j ≠ 0} = p - 1 := h
  unfold Rim
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, ZMod.card, hc]
  have hp := (Fact.out : p.Prime).pos
  omega

theorem rims_finrank (p : ℕ) [Fact p.Prime] :
    Module.finrank ℝ (Rim p × Rim p) = 4*p-2 := by
  rw [Module.finrank_prod, rim_finrank]
  have hp := (Fact.out : p.Prime).pos
  omega

end BHT10.Fourier
