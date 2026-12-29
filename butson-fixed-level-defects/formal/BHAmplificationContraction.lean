module

public import BHMainExceptionalSpaces
import BHMainExceptionalCross

public section

/-! Contract the ordered equations of a tensor product with a tangent vector
of its first factor. The weights below recover either of the two rows. -/

noncomputable section
namespace BHT11Amplify
open BHMain.Exceptional
open scoped ComplexConjugate

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

/-- Arrays solving all the ordered tangent equations over the given field. -/
abbrev Tangent (σ : F →+* ℂ) (K : Matrix I I ℂ) := ↥(space σ K)

variable {σ : F →+* ℂ} {K : Matrix I I ℂ} {H : Matrix J J ℂ}

/-- The two rows have the same weighted response, including on the diagonal. -/
theorem balance (X : Tangent σ K) (i t : I) :
    (∑ j, K i j * conj (K t j) * σ (X.val i j)) =
    ∑ j, K i j * conj (K t j) * σ (X.val t j) := by
  by_cases h : i = t
  · rw [h]
  · simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using X.property i t h

/-- Reversed row response used to weight the tensor equations. -/
private def weight (X : Tangent σ K) (i t : I) :=
  ∑ l, K t l * conj (K i l) * σ (X.val i l)

private theorem column (hK : hadamard K) (j : I) :
    (∑ t, K t j * conj (K t j)) = (Fintype.card I : ℂ) := by
  simp [hK.1]

variable [Nonempty I]

private theorem recover_first (hK : hadamard K) (X : Tangent σ K) (i j : I) :
    (∑ t, weight X i t * (K i j * conj (K t j))) =
    (Fintype.card I : ℂ) * σ (X.val i j) := by
  classical
  calc
    _ = ∑ l, (∑ t, K t l * conj (K t j)) *
        (K i j * conj (K i l) * σ (X.val i l)) := by
      simp only [weight, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [Fintype.sum_eq_single j]
      · rw [column hK, hK.1, one_mul]
      · intro l ne
        rw [columns hK _ _ ne, zero_mul]

private theorem recover_second (hK : hadamard K) (X : Tangent σ K) (t j : I) :
    (∑ i, weight X i t * (K i j * conj (K t j))) =
    (Fintype.card I : ℂ) * σ (X.val t j) := by
  classical
  have alt (i : I) : weight X i t = ∑ l, K t l * conj (K i l) * σ (X.val t l) :=
    (balance X t i).symm
  calc
    _ = ∑ l, (∑ i, K i j * conj (K i l)) *
        (K t l * conj (K t j) * σ (X.val t l)) := by
      simp only [alt, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Fintype.sum_eq_single j]
      · rw [column hK, hK.1, one_mul]
      · intro l ne
        rw [columns hK _ _ (Ne.symm ne), zero_mul]

omit [Nonempty I] in
private theorem gather (X : Tangent σ K) (Z : Tangent σ (product K H))
    (w : I → I → I → ℂ) (hw : ∀ i j, (∑ t, w i t j) =
      (Fintype.card I : ℂ) * σ (X.val i j)) (a : J) (c : J → ℂ) :
    (∑ i, ∑ t, ∑ j, ∑ b, w i t j * c b * σ (Z.val (i,a) (j,b))) =
    (Fintype.card I : ℂ) *
      ∑ b, c b * σ (∑ i, ∑ j, X.val i j * Z.val (i,a) (j,b)) := by
  calc
    _ = ∑ i, ∑ j, ∑ b, (∑ t, w i t j) * c b * σ (Z.val (i,a) (j,b)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [hw, map_sum, map_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring

/-- Scalar contraction preserves the ordered tangent equations. -/
theorem contracted (hK : hadamard K) (X : Tangent σ K)
    (Z : Tangent σ (product K H)) :
    (Matrix.of fun a b => ∑ i, ∑ j, X.val i j * Z.val (i,a) (j,b)) ∈ space σ H := by
  intro a u _
  let c := fun b => H a b * conj (H u b)
  let d := fun p q => product K H p q
  have nz : (Fintype.card I : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := I)).ne'
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  apply mul_left_cancel₀ nz
  calc
    _ = ∑ i, ∑ t, weight X i t *
        ∑ q, d (i,a) q * conj (d (t,u) q) * σ (Z.val (i,a) q) := by
      rw [← gather X Z (fun i t j => weight X i t * (K i j * conj (K t j)))
        (recover_first hK X) a c]
      simp only [Fintype.sum_prod_type, Finset.mul_sum, c, d, product, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i, ∑ t, weight X i t *
        ∑ q, d (i,a) q * conj (d (t,u) q) * σ (Z.val (t,u) q) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
        congrArg (weight X i t * ·) (balance Z (i,a) (t,u))
    _ = _ := by
      rw [Finset.sum_comm]
      rw [← gather X Z (fun t i j => weight X i t * (K i j * conj (K t j)))
        (recover_second hK X) u c]
      simp only [Fintype.sum_prod_type, Finset.mul_sum, c, d, product, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

/-- Pair the first factor with a tangent and keep the second pair of indices. -/
@[expose] def contract (hK : hadamard K) (X : Tangent σ K) :
    Tangent σ (product K H) →ₗ[F] Tangent σ H where
  toFun Z := ⟨_, contracted hK X Z⟩
  map_add' Z Y := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change (∑ i, ∑ j, X.val i j * (Z.val (i,a) (j,b) + Y.val (i,a) (j,b))) =
      (∑ i, ∑ j, X.val i j * Z.val (i,a) (j,b)) +
        ∑ i, ∑ j, X.val i j * Y.val (i,a) (j,b)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' s Z := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change (∑ i, ∑ j, X.val i j * (s * Z.val (i,a) (j,b))) =
      s * ∑ i, ∑ j, X.val i j * Z.val (i,a) (j,b)
    simp only [Finset.mul_sum, mul_left_comm s]

end BHT11Amplify
