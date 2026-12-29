module

public import Cyc22EraseSegreFlatBasis
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem blend_sum {ι κ : Type} [Fintype ι] (s : R) (B : ι → R)
    (f : κ → ι → Param) (U : Finset κ) :
    blend s B (∑ i ∈ U, f i) = ∑ i ∈ U, blend s B (f i) := by
  induction U using Finset.induction_on with
  | empty => simp [blend]
  | @insert i U fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh,← ih]
    exact blend_add _ _ _ _

/-- Use just m+1 powers and m coefficient slots. Dependence is over the
    polynomial ring itself; no field of fractions or field-valued point
    of the moving ring is introduced. -/
theorem radial_dependence {s : R} {m : ℕ} {B : Fin m → R} {Q : Param}
    (q0 : ev (0:ℂ) Q = 1) (cover : Cover s B Q) (g : R) :
    ∃ c : Fin (m+1) → Param, (∑ i, ev s (c i) * g^i.val) = 0 ∧ ∃ i, c i ≠ 0 := by
  have nq : Q ≠ 0 := by
    intro h
    rw [h,map_zero] at q0
    exact zero_ne_one q0
  let j (i : Fin (m+1)) : ℕ := Classical.choose (cover (g^i.val))
  have ready (i : Fin (m+1)) : Made s B (ev s Q ^ j i * g^i.val) :=
    Classical.choose_spec (cover (g^i.val))
  let w (i : Fin (m+1)) : Fin m → Param := Classical.choose (ready i)
  have reprW (i : Fin (m+1)) : ev s Q ^ j i * g^i.val = blend s B (w i) :=
    Classical.choose_spec (ready i)
  have not_free : ¬ LinearIndependent Param w := by
    intro free
    have h := free.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.not_succ_le_self m h
  obtain ⟨c,dead,i,nz⟩ := Fintype.not_linearIndependent_iff.mp not_free
  refine ⟨fun k => c k * Q ^ j k,?_,i,mul_ne_zero nz (pow_ne_zero _ nq)⟩
  calc
    _ = ∑ k, blend s B (c k • w k) := by
      apply Finset.sum_congr rfl
      intro k _
      change ev s (c k * Q ^ j k) * g^k.val = blend s B (fun l => c k * w k l)
      rw [blend_mul,← reprW,map_mul,map_pow,mul_assoc]
    _ = blend s B (∑ k, c k • w k) := (blend_sum s B (fun k => c k • w k) Finset.univ).symm
    _ = 0 := by rw [dead]; simp [blend]

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
