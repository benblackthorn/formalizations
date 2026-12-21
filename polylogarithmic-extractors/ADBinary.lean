module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ApproximateDuality

/-! Coset masses for points and uniform sets. -/

public section
noncomputable section

namespace ApproximateDuality

/-! ## Most likely points -/

section Points

variable {G D A : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- The coset of the trivial subgroup through `x` carries the mass of `x`. -/
theorem cosetMass_bot (p : Law G) (x : G) : cosetMass p ⊥ x = p.mass x := by
  classical
  unfold cosetMass
  simp [AddSubgroup.mem_bot, sub_eq_zero]

end Points

/-! ## Uniform sets -/

section Uniform

variable {G : Type} [Fintype G] [DecidableEq G]

/-- The uniform law on a nonempty finite set. -/
def uniformLaw (S : Finset G) (hS : S.Nonempty) : Law G where
  mass x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  nonneg x := by
    split_ifs <;> positivity
  total := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne')

/-- The mass of the uniform law. -/
theorem uniformLaw_mass (S : Finset G) (hS : S.Nonempty) (x : G) :
    (uniformLaw S hS).mass x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp only [uniformLaw]

open Classical in
/-- Under the uniform law a coset has the relative size of its intersection with the set. -/
theorem cosetMass_uniformLaw [AddCommGroup G] (S : Finset G) (hS : S.Nonempty)
    (H : AddSubgroup G) (x : G) :
    cosetMass (uniformLaw S hS) H x = ((S.filter (fun z => z - x ∈ H)).card : ℝ) / S.card := by
  unfold cosetMass
  simp only [uniformLaw_mass]
  have hswap : ∀ z, (if z - x ∈ H then (if z ∈ S then (S.card : ℝ)⁻¹ else 0) else 0) =
      if z ∈ S then (if z - x ∈ H then (S.card : ℝ)⁻¹ else 0) else 0 := by
    intro z
    split_ifs <;> rfl
  simp only [hswap]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

end Uniform

end ApproximateDuality
