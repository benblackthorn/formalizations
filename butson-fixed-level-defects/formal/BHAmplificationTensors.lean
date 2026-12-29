module

public import BHAmplificationContraction

public section

/-! Pure tensors solve the ordered equations, and contraction on them
has a simple formula in terms of the ordinary bilinear pairing. -/

noncomputable section
namespace BHT11Amplify
open scoped ComplexConjugate

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]
variable {σ : F →+* ℂ} {K : Matrix I I ℂ} {H : Matrix J J ℂ}

/-- The response of a product row is the product of the two responses. -/
private theorem factor_response (X : Tangent σ K) (Y : Tangent σ H)
    (p q r : I × J) :
    (∑ t, product K H p t * conj (product K H q t) * σ (X.val r.1 t.1 * Y.val r.2 t.2)) =
    (∑ j, K p.1 j * conj (K q.1 j) * σ (X.val r.1 j)) *
      ∑ b, H p.2 b * conj (H q.2 b) * σ (Y.val r.2 b) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [product, Matrix.of_apply, map_mul]
  ring

/-- The tensor of two tangents is tangent to the product. -/
def weave (X : Tangent σ K) (Y : Tangent σ H) : Tangent σ (product K H) :=
  ⟨Matrix.of fun i j => X.val i.1 j.1 * Y.val i.2 j.2, by
    intro p q _
    simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    rw [factor_response, factor_response, balance X p.1 q.1, balance Y p.2 q.2]⟩

/-- Exchange the two factors, acting on both the row and column pairs. -/
@[expose] def exchange : Tangent σ (product K H) →ₗ[F] Tangent σ (product H K) where
  toFun Z := ⟨Matrix.of fun p q => Z.val p.swap q.swap, by
    intro p q ne
    have e := Z.property p.swap q.swap (fun h => ne (Prod.swap_injective h))
    rw [Fintype.sum_prod_type, Finset.sum_comm] at e
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    simp only [product, Matrix.of_apply, Prod.swap, map_mul]
    ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Swapping the woven tensor exchanges its factors. -/
theorem exchange_weave (X : Tangent σ K) (Y : Tangent σ H) :
    exchange (weave X Y) = weave Y X := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact mul_comm _ _

/-- Pair a fixed tangent with each tangent by summing products of entries. -/
@[expose] def pair (X : Tangent σ K) : Tangent σ K →ₗ[F] F where
  toFun Y := ∑ i, ∑ j, X.val i j * Y.val i j
  map_add' Y Z := by
    change (∑ i, ∑ j, X.val i j * (Y.val i j + Z.val i j)) =
      (∑ i, ∑ j, X.val i j * Y.val i j) + ∑ i, ∑ j, X.val i j * Z.val i j
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' s Y := by
    change (∑ i, ∑ j, X.val i j * (s * Y.val i j)) =
      s * ∑ i, ∑ j, X.val i j * Y.val i j
    simp only [Finset.mul_sum, mul_left_comm s]

/-- On a pure tensor contraction scales the second factor by the first pairing. -/
theorem contract_weave [Nonempty I] (hK : hadamard K) (U X : Tangent σ K)
    (Y : Tangent σ H) :
    contract hK U (weave X Y) = pair U X • Y := by
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  change (∑ i, ∑ j, U.val i j * (X.val i j * Y.val a b)) =
    (∑ i, ∑ j, U.val i j * X.val i j) * Y.val a b
  simp only [Finset.sum_mul, mul_assoc]

end BHT11Amplify
