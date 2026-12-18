module

public import ConductorDescent.Further.AtFortyFour.Fibres.Actual

/-!
# The packet identity after summation over the prime factor
-/

public section

namespace ConductorDescent.FortyFour

open Finset Interval.Spectrum

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {m n : ℕ} [NeZero m]

private theorem product_sum (A B : J → ℂ) :
    (∑ i, χ i * A i) * star (∑ i, χ i * B i) =
      ∑ j, (∑ i, A i * star (B (i+j))) * χ (-j) := by
  simp only [star_sum, star_mul, sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => A i * star (B (i+j)) * χ (-j))]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft i)]
  apply sum_congr rfl
  intro j _
  have one : χ i * star (χ i) = 1 := by
    rw [← character_neg, ← character_add, add_neg_cancel, character_zero]
  rw [Equiv.coe_addLeft, character_add, star_mul, character_neg]
  linear_combination (A i * star (B (i+j)) * star (χ j)) * one

variable (H : Higher 3 n G) (f : Chart k G) (s : ZMod m)

/-- The higher row on the cell with exponent residue `b` in the given fibre, extended by zero. -/
@[expose]
noncomputable def restricted (c : I) (b : ZMod m) (i : J) : ℂ :=
  if (code H f c i : ZMod m) = b then tone H f c i else 0

omit [NeZero m] in
private theorem expand_block (c : I) (b : ZMod m) :
    block H f c b = ∑ i, χ i * restricted H f c b i := by simp [block, restricted, mul_ite]

private theorem collapse (c t : I) (i j : J) :
    ∑ b, restricted H f c b i * star (restricted H f t (b-s) j) =
    if (code H f c i : ZMod m) - code H f t j = s then
      tone H f c i * star (tone H f t j) else 0 := by
  rw [sum_eq_single_of_mem (code H f c i : ZMod m) (mem_univ _)]
  · have eq : (code H f t j : ZMod m) = code H f c i - s ↔
        (code H f c i : ZMod m) - code H f t j = s := by
      rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
    simp [restricted, eq, apply_ite star, mul_ite]
  intro b _ h
  simp [restricted, Ne.symm h]

theorem block_identity (hm : m ∣ 3^(n+1)) (hs : Active 3 s) (d : I) :
    ∑ c, ∑ b, block H f c b * star (block H f (plus k c d) (b-s)) = 0 := by
  simp only [expand_block, product_sum]
  have swap {α : Type} (g : α → J → ℂ) [Fintype α] :
      (∑ a, ∑ j, g a j * χ (-j)) = ∑ j, (∑ a, g a j) * χ (-j) := by
    simp_rw [sum_mul]
    exact sum_comm
  simp only [swap]
  apply sum_eq_zero
  intro j _
  have h := packet H hm s hs (f.lag (d,j))
  rw [← Equiv.sum_comp f.point, Fintype.sum_prod_type] at h
  simp_rw [f.move] at h
  apply mul_eq_zero_of_left
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  simp only [collapse, tone, code]
  rfl

end ConductorDescent.FortyFour
