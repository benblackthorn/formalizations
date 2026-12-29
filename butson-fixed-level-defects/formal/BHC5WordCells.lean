module

public import BHC5TowerBalance
public import BHC5PhysicalFixed
public import BHC5RowFixed

public section

/-! One zip on the two labelled axes, independent of u. Reindexing
is applied to both axes of B and every component of its test vector. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical

/-- Tensor word of seed and Fourier cells indexing one phase coordinate. -/
abbrev Address (q r : ℕ) := Fin r → Site × Partial.Sites q

/-- Convert a word of grouped cells into the physical row and column words. -/
def zipCells (q r : ℕ) : Address q r ≃ Word q r × Word q r where
  toFun x := (fun t => (cells q (x t)).1, fun t => (cells q (x t)).2)
  invFun p := fun t => (cells q).symm (p.1 t, p.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear reindexing of the physical phase array by a word of grouped cells. -/
def align (q r : ℕ) :
    Matrix (Word q r) (Word q r) ℂ ≃ₗ[ℂ] (Address q r → ℂ) where
  toFun Y x := vector Y (zipCells q r x)
  invFun f := Matrix.of fun i j => f ((zipCells q r).symm (i,j))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {q r : ℕ} [NeZero q] {ξ ζ : ℂ}

theorem tensor_cell (χ : Phase ℂ) (ξ : ℂ) (u : (ZMod q)ˣ) (x y : Address q r) :
    rectangle (Cyclo.twist (tower q r χ ξ) u) (zipCells q r x) (zipCells q r y) =
      Moments.tensor r (onCells χ ξ u) x y := by
  rw [twist_tensor]
  let A := raised χ ξ u
  let i := fun t => (cells q (x t)).1
  let j := fun t => (cells q (x t)).2
  let k := fun t => (cells q (y t)).1
  let l := fun t => (cells q (y t)).2
  change (Fintype.card (Word q r) : ℂ)⁻¹ *
      ((∏ t, A (i t) (l t)) * conj (∏ t, A (k t) (l t)) *
        (∏ t, A (k t) (j t)) * conj (∏ t, A (i t) (j t))) =
    ∏ t, (Fintype.card (Axis × ZMod q) : ℂ)⁻¹ *
      (A (i t) (l t) * conj (A (k t) (l t)) * A (k t) (j t) * conj (A (i t) (j t)))
  simp only [Word, Fintype.card_fun, Nat.cast_pow, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, inv_pow]

theorem tensor_eval (χ : Phase ℂ) (ξ : ℂ) (u : (ZMod q)ˣ)
    (Y : Matrix (Word q r) (Word q r) ℂ) (x : Address q r) :
    (Moments.tensor r (onCells χ ξ u)).mulVec (align q r Y) x =
    (rectangle (Cyclo.twist (tower q r χ ξ) u)).mulVec (vector Y) (zipCells q r x) := by
  change (∑ y, Moments.tensor r (onCells χ ξ u) x y * align q r Y y) =
    ∑ p, rectangle (Cyclo.twist (tower q r χ ξ) u) (zipCells q r x) p * vector Y p
  refine Fintype.sum_equiv (zipCells q r) _ _ ?_
  intro y
  exact congrArg (fun z => z * vector Y (zipCells q r y)) (tensor_cell χ ξ u x y).symm

theorem unit_rows (hζ : IsPrimitiveRoot ζ 5) (hz : IsPrimitiveRoot ξ q)
    (h : 5 ∣ q) (u : (ZMod q)ˣ) (Y : Matrix (Word q r) (Word q r) ℂ) :
    Y ∈ Numbered.rows (RingHom.id ℂ)
      (Cyclo.twist (tower q r (Integral.powers ζ hζ.pow_eq_one) ξ) u) ↔
    (Moments.tensor r (onCells (Integral.powers ζ hζ.pow_eq_one) ξ u)).mulVec
      (align q r Y) = align q r Y := by
  rw [row_fixed (twist_balanced hζ hz h u r)]
  constructor
  · intro eq
    funext x
    exact (tensor_eval _ ξ u Y x).trans (congrFun eq (zipCells q r x))
  · intro eq
    funext p
    obtain ⟨x,rfl⟩ := (zipCells q r).surjective p
    exact (tensor_eval _ ξ u Y x).symm.trans (congrFun eq x)

end Butson.SheetMeasure.Physical
end
