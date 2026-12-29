module

public import Cyc22ZeroRepeatActualThreePairGrades
public import Cyc22ZeroRepeatFrameMoments
public import Cyc22BandEightConstantGradeThree

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (opp)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Cubic contribution from the omitted key and the centered moment data. -/
@[expose] def cubicOmission (δ y A p₃ s p b : F) : F :=
  (δ^3/6-δ*A/2-δ*y^2/2-3*p₃)*b^3 +
    (δ*s*y^2/3)*b^2 + (δ*y^2*(s^2-4*p)/6)*b

/-- Quartic contribution from the omitted key and the two gap parameters. -/
@[expose] def quarticOmission (δ y A p₃ K₄ s p b : F) : F :=
  let r := s^2-4*p
  let H₂ := y^2*(r+2*s*b-3*b^2)
  let u := δ*b
  u^4/24+H₂*u^2/12+H₂^2/120-A*b^2*u^2/4-A*b^2*H₂/12-3*p₃*b^3*u-K₄*b^4

theorem quartic_omission_expand (δ y A p₃ K₄ s p b : F) :
    quarticOmission δ y A p₃ K₄ s p b =
      (δ^4/24-A*δ^2/4-3*δ*p₃-K₄)*b^4 +
      (δ^2-A)*y^2/12*((s^2-4*p)*b^2+2*s*b^3-3*b^4) +
      y^4/120*((s^2-4*p)^2+4*s*(s^2-4*p)*b+
        (4*s^2-6*(s^2-4*p))*b^2-12*s*b^3+9*b^4) := by
  unfold quarticOmission
  dsimp
  field_simp; ring

/-- Same physical order: pairs 01, 02, 12 read their omitted keys through
the specified permutation (0 2), not by cardinal equality. -/
theorem omitted_frame_moment {V : Shore}
    (hV : V ∈ BandEight.ConstantColumns.columns)
    (beta : Fin 2) (hb : (keys V beta).card = 5)
    (sep : Disjoint (keys V beta) (keys V (opp beta)))
    (n : Fin 3 ≃ ↥(keys V (opp beta))) (N : Fin 3 → F)
    (readN : ∀ i, N i = (n i).val) (j : ℕ) :
    let W := originalOppositeFrame hV
    (∑ i, W.keyWeight (pairOmit N i) * (pairOmit N i-W.o)^j) = W.m j := by
  dsimp
  let W := originalOppositeFrame hV
  let π := Equiv.swap (0 : Fin 3) 2
  have read (i : Fin 3) : pairOmit N i = (n (π i)).val := by
    fin_cases i
    · simpa [pairOmit,π] using readN 2
    · simpa [pairOmit,π,Equiv.swap_apply_def] using readN 1
    · simpa [pairOmit,π] using readN 0
  calc
    _ = ∑ i, W.keyWeight (n (π i)).val * ((n (π i)).val-W.o)^j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [read]
    _ = ∑ i, W.keyWeight (n i).val * ((n i).val-W.o)^j :=
      Equiv.sum_comp π (fun i => W.keyWeight (n i).val * ((n i).val-W.o)^j)
    _ = _ := frame_weighted_ordered_moment hV beta hb sep n j

theorem cubic_from_original_weighted
    {V : Shore} (hV : V ∈ BandEight.ConstantColumns.columns)
    (δ y A p₂ p₃ scale : F) (hscale : scale ≠ 0) (N weights : Fin 3 → F)
    (weight_eq : ∀ i, weights i = scale*(originalOppositeFrame hV).keyWeight (pairOmit N i))
    (moment : ∀ j, (∑ i, (originalOppositeFrame hV).keyWeight (pairOmit N i) *
      (pairOmit N i-(originalOppositeFrame hV).o)^j) = (originalOppositeFrame hV).m j)
    (newton : p₂ = -2*A)
    (h2 : (originalOppositeFrame hV).gradeTwo δ y A = 0)
    (actual : ∑ i, weights i * cubicOmission δ y A p₃
      (originalOppositeFrame hV).s (originalOppositeFrame hV).p
      (pairOmit N i-(originalOppositeFrame hV).o) = 0) :
    3*p₃ = 2*δ*p₂ := by
  let W := originalOppositeFrame hV
  have bridge : (∑ i, weights i * cubicOmission δ y A p₃ W.s W.p (pairOmit N i-W.o)) =
      scale * W.gradeThree δ y A p₃ := by
    rw [OppositeFrame.gradeThree, ← moment 3, ← moment 2, ← moment 1]
    simp only [Fin.sum_univ_three, weight_eq, cubicOmission]
    ring
  change (∑ i, weights i * cubicOmission δ y A p₃ W.s W.p (pairOmit N i-W.o)) = 0 at actual
  rw [bridge] at actual
  exact row_p3_of_grades hV δ y A p₂ p₃ newton h2 ((mul_eq_zero.mp actual).resolve_left hscale)

private theorem quartic_scalar
    (δ y A p₂ p₃ E₄ s p v : F)
    (hA : A = δ^2-y^2) (hp : p₂ = 2*(y^2-δ^2)) (hc : 3*p₃ = 2*δ*p₂) :
    let r := s^2-4*p
    let m4 := (s^2-p)*v
    (δ^4/24-A*δ^2/4-3*δ*p₃-E₄)*m4 +
      (δ^2-A)*y^2/12*(r*v+2*s*(s*v)-3*m4) +
      y^4/120*((4*s^2-6*r)*v-12*s*(s*v)+9*m4) =
    m4*((δ^2-y^2)*(7*δ^2-5*y^2)-E₄) := by
  have cubic : 3*δ*p₃ = 2*δ^2*p₂ := by linear_combination δ*hc
  dsimp
  rw [cubic,hA,hp]
  simp only [div_eq_mul_inv, show (24 : F)⁻¹ = 6 by decide +kernel,
    show (4 : F)⁻¹ = 3 by decide +kernel,
    show (12 : F)⁻¹ = 1 by decide +kernel,
    show (120 : F)⁻¹ = 10 by decide +kernel]
  have hc11 : (11 : F) = 0 := by decide +kernel
  linear_combination (δ^2*y^2*(s^2-p) + y^4*(-5*s^2+14*p))*v*hc11

theorem quartic_from_original_weighted
    {V : Shore} (hV : V ∈ BandEight.ConstantColumns.columns)
    (δ y A p₂ p₃ E₄ scale : F) (hscale : scale ≠ 0) (N weights : Fin 3 → F)
    (weight_eq : ∀ i, weights i = scale*(originalOppositeFrame hV).keyWeight (pairOmit N i))
    (moment : ∀ j, (∑ i, (originalOppositeFrame hV).keyWeight (pairOmit N i) *
      (pairOmit N i-(originalOppositeFrame hV).o)^j) = (originalOppositeFrame hV).m j)
    (newton : p₂ = -2*A)
    (h2 : (originalOppositeFrame hV).gradeTwo δ y A = 0)
    (hc : 3*p₃ = 2*δ*p₂)
    (actual : ∑ i, weights i * quarticOmission δ y A p₃ E₄
      (originalOppositeFrame hV).s (originalOppositeFrame hV).p
      (pairOmit N i-(originalOppositeFrame hV).o) = 0) :
    E₄ = (δ^2-y^2)*(7*δ^2-5*y^2) := by
  let W := originalOppositeFrame hV
  let r := W.s^2-4*W.p
  obtain ⟨hA,hp⟩ := row_coordinates_of_grade_two hV δ y A p₂ newton h2
  obtain ⟨m0,m1,m2,m3,m4⟩ := W.moments
  have bridge : (∑ i, weights i * quarticOmission δ y A p₃ E₄ W.s W.p
      (pairOmit N i-W.o)) = scale *
      ((δ^4/24-A*δ^2/4-3*δ*p₃-E₄)*W.m 4 +
       (δ^2-A)*y^2/12*(r*W.m 2+2*W.s*W.m 3-3*W.m 4) +
       y^4/120*(r^2*W.m 0+4*W.s*r*W.m 1+(4*W.s^2-6*r)*W.m 2-
         12*W.s*W.m 3+9*W.m 4)) := by
    rw [← moment 4, ← moment 3, ← moment 2, ← moment 1, ← moment 0]
    simp only [Fin.sum_univ_three, weight_eq, quartic_omission_expand, pow_zero, mul_one]
    dsimp [r]
    ring
  change (∑ i, weights i * quarticOmission δ y A p₃ E₄ W.s W.p (pairOmit N i-W.o)) = 0 at actual
  rw [bridge,m0,m1,m2,m3,m4] at actual
  simp only [mul_zero,zero_add] at actual
  have E := (mul_eq_zero.mp actual).resolve_left hscale
  have val := quartic_scalar δ y A p₂ p₃ E₄ W.s W.p W.v hA hp hc
  dsimp only at val
  dsimp only [r] at E
  rw [val] at E
  exact (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left W.scale_ne)).symm

end RF.CyclicRootRoles.At22.ZeroRepeat
