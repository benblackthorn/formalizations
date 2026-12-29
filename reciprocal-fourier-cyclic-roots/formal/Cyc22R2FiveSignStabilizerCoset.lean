module

public import Cyc22R2FiveSignQuadraticSupport
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-!
A nonidentity multiplier stabilizing a five-key mask away from zero
has fifth power one: compare the product of the five nonzero keys
with the product of their scaled image. Its orbit through any key
has five distinct labels, hence is the whole mask. All those keys
have the same quadratic sign, so the mask is one exact sign class.

The only scalar checks are the sizes of the two fixed quadratic
sign level sets in F11. No labelled mask scan, actual-zero
acquisition, width-ten flat theorem, or build.
-/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem c22R2_fiveSign_multiplier_pow_five
    (T : Finset (ZMod 11)) (hCard : T.card = 5) (hT0 : (0 : ZMod 11) ∉ T)
    (rho : ZMod 11) (hRho : rho ≠ 0) (hStab : T.image (fun y => rho*y) = T) :
    rho^5 = 1 := by
  have hInjective : Set.InjOn (fun y : ZMod 11 => rho*y) (T : Set (ZMod 11)) :=
    fun _ _ _ _ he => mul_left_cancel₀ hRho he
  have hProducts : (∏ y ∈ T.image (fun x => rho*x), y) = ∏ y ∈ T, rho*y :=
    Finset.prod_image hInjective
  rw [hStab,Finset.prod_mul_distrib,Finset.prod_const,hCard] at hProducts
  have hNonzero : (∏ y ∈ T, y) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun y hy he => hT0 (he ▸ hy))
  apply mul_right_cancel₀ hNonzero
  exact hProducts.symm.trans (one_mul _).symm

theorem c22R2_fiveSign_nontrivial_stabilizer_is_quadratic_class
    (T : Finset (ZMod 11)) (hCard : T.card = 5) (hT0 : (0 : ZMod 11) ∉ T)
    (rho : ZMod 11) (hRho : rho ≠ 0) (hNotOne : rho ≠ 1)
    (hStab : T.image (fun y => rho*y) = T) :
    ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      ∀ y ≠ 0, c22R2IntegerSign T y = eps*c22R3QuadraticSign y := by
  have hPow := c22R2_fiveSign_multiplier_pow_five T hCard hT0 rho hRho hStab
  have hPrim : IsPrimitiveRoot rho 5 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 5)
      ((Polynomial.mem_nthRootsFinset (by decide : 0 < 5) (1 : ZMod 11)).mpr hPow) hNotOne
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < T.card from by rw [hCard]; decide)
  have ht0 : t ≠ 0 := fun h => hT0 (h ▸ ht)
  let orbit := (Finset.univ : Finset (Fin 5)).image (fun i => rho^i.val*t)
  have hClosed (n : ℕ) : rho^n*t ∈ T := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using ht
    | succ n ih =>
        have h : rho*(rho^n*t) ∈ T.image (fun y => rho*y) :=
          Finset.mem_image.mpr ⟨rho^n*t,ih,rfl⟩
        rw [hStab] at h
        simpa only [pow_succ',mul_assoc] using h
  have hOrbitSub : orbit ⊆ T := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hClosed i.val
  have hInjective : Function.Injective (fun i : Fin 5 => rho^i.val*t) := by
    intro i j hij
    exact Fin.ext (hPrim.pow_inj i.isLt j.isLt (mul_right_cancel₀ ht0 hij))
  have hOrbitCard : orbit.card = 5 := by
    change ((Finset.univ : Finset (Fin 5)).image (fun i => rho^i.val*t)).card = 5
    rw [Finset.card_image_of_injective _ hInjective,Finset.card_univ,Fintype.card_fin]
  have hOrbit : orbit = T :=
      Finset.eq_of_subset_of_card_le hOrbitSub (hCard.trans hOrbitCard.symm).le
  have hSameSign (y : ZMod 11) (hy : y ∈ T) : c22R3QuadraticSign y = c22R3QuadraticSign t := by
    rw [← hOrbit] at hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have hVal : (rho^i.val*t)^(5 : ℕ) = t^5 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm i.val 5,pow_mul,hPow,one_pow,one_mul]
    simp only [c22R3QuadraticSign,ite_eq_right (mul_ne_zero (pow_ne_zero i.val hRho) ht0),
      ite_eq_right ht0,hVal]
  let level := (Finset.univ : Finset (ZMod 11)).filter
      (fun y => c22R3QuadraticSign y = c22R3QuadraticSign t)
  have hTSign := c22_r3_quadraticSign_values_of_ne_zero t ht0
  have hLevelCard : level.card = 5 := by
    change ((Finset.univ : Finset (ZMod 11)).filter (fun y =>
      c22R3QuadraticSign y = c22R3QuadraticSign t)).card = 5
    rcases hTSign with h | h
    · rw [h]; decide
    · rw [h]; decide
  have hTLevel : T = level :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y,hSameSign y hy⟩)
      (hLevelCard.trans hCard.symm).le
  refine ⟨-c22R3QuadraticSign t,?_,?_⟩
  · rcases hTSign with h | h <;> norm_num [h]
  · intro y hy0
    by_cases hy : y ∈ T
    · have he := hSameSign y hy
      rcases hTSign with h | h <;> norm_num [c22R2IntegerSign,hy,he,h]
    · have hDiff : c22R3QuadraticSign y ≠ c22R3QuadraticSign t := by
        intro h
        apply hy
        rw [hTLevel]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,h⟩
      rcases hTSign with ht' | ht' <;>
        rcases c22_r3_quadraticSign_values_of_ne_zero y hy0 with hy' | hy' <;>
        norm_num [c22R2IntegerSign,hy,ht',hy'] at hDiff <;>
        norm_num [c22R2IntegerSign,hy,ht',hy']

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
