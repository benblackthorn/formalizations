module

public import BHP7FirstFactor
public import BHC5RowDual

import BHC5RowIncidence
import Mathlib.Data.Fintype.BigOperators

public section

/-! A change of coordinates along the real factor only. It is indexed
by its two ordered rows; it does not exchange the seed's two axes. -/

noncomputable section
open BHP3Rect Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.EightGap

/-- Outer blocks indexed by two real-factor indices, each a vector on the seed cells. -/
abbrev Slices (J I : Type) := J → J → I × I → ℂ

variable {I J : Type} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ}

/-- Change outer coordinates using the row quotients of the real tensor factor. -/
def spread (K : Matrix J J ℝ) (Y : Matrix (J × I) (J × I) ℂ) : Slices J I :=
  fun a b p => Physical.readRow (liftK K) a (fun j => Y (a,p.1) (j,p.2)) b

/-- Recover the product array by the inverse outer row transformation. -/
def gather (K : Matrix J J ℝ) (X : Slices J I) : Matrix (J × I) (J × I) ℂ :=
  Matrix.of fun p t => Physical.synthRow (liftK K) p.1 (fun b => X p.1 b (p.2,t.2)) t.1

/-- Linear equivalence between product arrays and the transformed outer blocks. -/
@[expose] def reframe [Nonempty J] (h : RealHadamard K) (I : Type) :
    Matrix (J × I) (J × I) ℂ ≃ₗ[ℂ] Slices J I where
  toFun := spread K
  invFun := gather K
  left_inv Y := by
    apply Matrix.ext
    rintro ⟨a,i⟩ ⟨j,l⟩
    exact congrFun (Physical.synth_read h.balanced a (fun t => Y (a,i) (t,l))) j
  right_inv X := by
    funext a b p
    exact congrFun (Physical.read_synth h.balanced a (fun t => X a t p)) b
  map_add' Y Z := by
    funext a b p
    simp only [spread, Physical.readRow, Pi.add_apply, Matrix.add_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    funext a b p
    simp only [spread, Physical.readRow, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

variable [Fintype I]

/-- Coupled row equation on two opposite blocks, including the equal-row case. -/
@[expose] def link (A : Matrix I I ℂ) (X Z : I × I → ℂ) : Prop :=
  ∀ i k, (∑ l, A i l * conj (A k l) * (X (i,l) - Z (k,l))) = 0

omit [DecidableEq J] in
theorem unroll (K : Matrix J J ℝ) (A : Matrix I I ℂ)
    (Y : Matrix (J × I) (J × I) ℂ) (a b : J) (i k : I) :
    (∑ p, ordered K A (a,i) p * conj (ordered K A (b,k) p) *
      (Y (a,i) p - Y (b,k) p)) =
    ∑ l, A i l * conj (A k l) * (spread K Y a b (i,l) - spread K Y b a (k,l)) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [ordered, Matrix.of_apply, map_mul, fixed_sign, spread, Physical.readRow]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [DecidableEq J] in
theorem coupled (K : Matrix J J ℝ) (A : Matrix I I ℂ) (Y : Matrix (J × I) (J × I) ℂ) :
    Y ∈ Numbered.rows (RingHom.id ℂ) (ordered K A) ↔
      ∀ a b, link A (spread K Y a b) (spread K Y b a) := by
  rw [Cyclo.all_rows]
  constructor
  · intro h a b i k
    exact (unroll K A Y a b i k).symm.trans (h (a,i) (b,k))
  · rintro h ⟨a,i⟩ ⟨b,k⟩
    exact (unroll K A Y a b i k).trans (h a b i k)

end Butson.EightGap
end
