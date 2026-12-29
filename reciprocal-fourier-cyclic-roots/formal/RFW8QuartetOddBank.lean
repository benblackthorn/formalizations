module

public import RFCentralUniversalFourierFour
import RFCentralMinorAffine
import RFW8PrimeBankReadIdentity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fin.VecNotation

public section

noncomputable section
namespace RF.Central11.CoefficientSaturation

open scoped BigOperators

/-- A unit coefficient in the already proved universal fixed bank.
Only the sixteen literal scalar entries are read here. -/
private def w8OddSlot (t u : Fin 4) : ZMod 11 :=
  (![![1,1,1,1], ![1,1,2,1], ![1,2,0,1], ![1,1,1,0]] :
    Fin 4 → Fin 4 → ZMod 11) t u

private theorem w8_fixed_bank_signed_unit (t u : Fin 4) :
    fixedVector t u (w8OddSlot t u) = 1 ∨
      fixedVector t u (w8OddSlot t u) = -1 := by
  fin_cases t <;> fin_cases u <;> decide

/-- The complete cyclic integer bank under the literal affine labels. -/
theorem w8_affine_quartet_bank_read {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (t u : Fin 4) (m n c d : ZMod 11) (hm : m ≠ 0) (hn : n ≠ 0)
    (σ τ : Equiv.Perm (Fin 4)) :
    minorBank (fun i => m * fixedLabel t (σ i) + c)
      (fun i => n * fixedLabel u (τ i) + d) =
      fun v => ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) *
        fixedVector t u ((v - ((∑ i, m * fixedLabel t (σ i)) * d +
          c * (∑ i, n * fixedLabel u (τ i)) + 4*c*d))*(m*n)⁻¹) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let a (i : Fin 4) := m * fixedLabel t (σ i) + c
  let b (i : Fin 4) := n * fixedLabel u (τ i) + d
  let α := m * n
  have ha : α ≠ 0 := mul_ne_zero hm hn
  let δ : ZMod 11 := (∑ i, m * fixedLabel t (σ i)) * d +
    c * (∑ i, n * fixedLabel u (τ i)) + 4*c*d
  let ε : ℤ := (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)
  let f := fixedVector t u
  let g (v : ZMod 11) : ℤ := ε * f ((v-δ)*α⁻¹)
  have inverse (x : ZMod 11) : (α*x+δ-δ)*α⁻¹ = x := by
    rw [add_sub_cancel_right]
    calc
      α*x*α⁻¹ = x*(α*α⁻¹) := by ring
      _ = x := by rw [mul_inv_cancel₀ ha, mul_one]
  let move : Equiv.Perm (ZMod 11) :=
    (Equiv.mulLeft₀ α ha).trans (Equiv.addRight δ)
  have gread (k : ZMod 11) :
      read q g k = (ε : ℂ) * character q k δ * read q f (k*α) := by
    unfold read
    calc
      _ = ∑ x : ZMod 11,
        character q k (α*x+δ) * (g (α*x+δ) : ℂ) := by
        symm
        exact Fintype.sum_equiv move _ _ (fun _ => rfl)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        change character q k (α*x+δ) * ((ε*f ((α*x+δ-δ)*α⁻¹) : ℤ) : ℂ) =
          (ε : ℂ)*character q k δ*(character q (k*α) x*(f x : ℂ))
        rw [inverse, character_add hq, character_scale hq, Int.cast_mul]
        ring
  have relabel (k : ZMod 11) :
      Matrix.det (fun i j : Fin 4 =>
        character q k (fixedLabel t (σ i)*fixedLabel u (τ j))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ)*((Equiv.Perm.sign τ : ℤ) : ℂ)*
        Matrix.det (fun i j : Fin 4 => character q k (fixedLabel t i*fixedLabel u j)) := by
    let M : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
      character q k (fixedLabel t i*fixedLabel u j)
    change ((M.submatrix id τ).submatrix σ id).det = _
    rw [Matrix.det_permute, Matrix.det_permute']
    change ((Equiv.Perm.sign σ : ℤ) : ℂ)*
      (((Equiv.Perm.sign τ : ℤ) : ℂ)*M.det) = _
    ring
  have all_read (k : ZMod 11) : read q (minorBank a b) k = read q g k := by
    rw [minor_bank_read hq, gread]
    change Matrix.det (fun i j : Fin 4 => character q k
      ((m*fixedLabel t (σ i)+c)*(n*fixedLabel u (τ j)+d))) = _
    rw [minor_translate hq c d k, minor_dilate hq m n k, relabel]
    have fbank : f = minorBank (fixedLabel t) (fixedLabel u) :=
      funext (fixed_vector_eq_bank t u)
    rw [fbank, minor_bank_read hq]
    simp only [α, ε, Int.cast_mul]
    ring
  have bank := w8_bank_equal_of_two_reads hq (minorBank a b) g (all_read 0) (all_read 1)
  exact bank

/-- Exact affine cyclic coefficient model: sign and common exponent shift
are kept, rather than discarding them as a norm statement would do. -/
theorem w8_affine_quartet_bank_signed_unit {q : ℂ} (hq : IsPrimitiveRoot q 11)
    (t u : Fin 4) (m n c d : ZMod 11) (hm : m ≠ 0) (hn : n ≠ 0)
    (σ τ : Equiv.Perm (Fin 4)) :
    ∃ j, minorBank (fun i => m * fixedLabel t (σ i) + c)
      (fun i => n * fixedLabel u (τ i) + d) j = 1 ∨
      minorBank (fun i => m * fixedLabel t (σ i) + c)
        (fun i => n * fixedLabel u (τ i) + d) j = -1 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let α := m*n
  have ha : α ≠ 0 := mul_ne_zero hm hn
  let δ : ZMod 11 := (∑ i, m * fixedLabel t (σ i)) * d +
    c * (∑ i, n * fixedLabel u (τ i)) + 4*c*d
  let ε : ℤ := (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)
  let j := α*w8OddSlot t u+δ
  have he := congrFun (w8_affine_quartet_bank_read hq t u m n c d hm hn σ τ) j
  change _ = ε * fixedVector t u ((α*w8OddSlot t u+δ-δ)*α⁻¹) at he
  rw [add_sub_cancel_right] at he
  have hi : α*w8OddSlot t u*α⁻¹ = w8OddSlot t u := by
    calc
      _ = w8OddSlot t u*(α*α⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha,mul_one]
  rw [hi] at he
  refine ⟨j,?_⟩
  rw [he]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
    rcases w8_fixed_bank_signed_unit t u with h | h <;> simp [ε, hσ, hτ, h]

end RF.Central11.CoefficientSaturation
end
