module

public import Cyc22R2FourSignPaleyFrameConstruction
public import Cyc22R3ActualSameRootGauss
public import Mathlib.Algebra.Algebra.Basic

public section

/-! Exact r=2,e=5 support readback once the selected literal Paley frame's sign mask is one
quadratic class. Its off-zero integer signs, not a new Fourier support, are identified with plus
or minus the quadratic character on that frame's keys. The signed-sum pullback then has exactly
four zeros in the time chart, hence seven original nonzero coefficients. The literal sign-class
identification is an explicit input. No claim here that every five-site class with a zero is a
coset, or that width ten is already excluded. The fixed scalar check concerns just
chi(1-v)=chi(-v) at the eleven possible v, not any mask enumeration. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (supportSites)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private def c22R2FiveSignTimeEquiv {K : Type*} [Field K] {xi : K} {a b : ZMod 11 → K}
    (P : C22R2PaleyFrame xi a b) : ZMod 11 ≃ ZMod 11 := by
  let d := P.x1-P.x0
  have hd : d ≠ 0 := sub_ne_zero.mpr P.x_ne.symm
  refine ⟨P.timeKey,fun v => P.x0+d*v,?_,?_⟩
  · intro x
    change P.x0+d*(d⁻¹*(x-P.x0)) = x
    rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
    ring
  · intro v
    change d⁻¹*(P.x0+d*v-P.x0) = v
    rw [show P.x0+d*v-P.x0 = d*v by ring,← mul_assoc,inv_mul_cancel₀ hd,one_mul]

/-- The fixed F11 time-chart equality set; both endpoints are
excluded automatically because chi(0)=0. -/
theorem c22R2_quadratic_time_equality_sites :
    ((Finset.univ : Finset (ZMod 11)).filter (fun v =>
      c22R3QuadraticSign (1-v) = c22R3QuadraticSign (-v))) = {4,5,7,8} := by decide

theorem c22R2_signedSum_of_literal_quadratic_signClass {K : Type*} [Field K] (xi : K)
    (T : Finset (ZMod 11)) (eps : ℤ) (hT0 : (0 : ZMod 11) ∉ T)
    (hSign : ∀ y ≠ 0, c22R2IntegerSign T y = eps*c22R3QuadraticSign y) (j : ZMod 11) :
    c22R2SignedSum xi T j = 1 + (eps : K)*c22R3Gauss xi j := by
  have hCoeff (y : ZMod 11) : algebraMap ℤ K (c22R2IntegerSign T y) =
      (if y=0 then (1 : K) else 0) + (eps : K)*(c22R3QuadraticSign y : K) := by
    change (c22R2IntegerSign T y : K) = _
    by_cases hy : y = 0
    · subst y
      simp only [c22R2IntegerSign,ite_eq_right hT0,ite_true,
        Int.cast_one,c22_r3_quadraticSign_zero,
        Int.cast_zero,mul_zero,add_zero]
    · rw [hSign y hy,Int.cast_mul,ite_eq_right hy,zero_add]
  have hAtZero : (∑ y : ZMod 11, (if y=0 then (1 : K) else 0) * xi^(j*y).val) = 1 := by
    calc
      _ = (if (0 : ZMod 11)=0 then (1 : K) else 0) * xi^(j*(0 : ZMod 11)).val := by
        refine Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) ?_
        intro y _ hy
        simp only [ite_eq_right hy,zero_mul]
      _ = 1 := by simp
  calc
    _ = ∑ y : ZMod 11, ((if y=0 then (1 : K) else 0) +
        (eps : K)*(c22R3QuadraticSign y : K))*xi^(j*y).val := by
      unfold c22R2SignedSum
      exact Finset.sum_congr rfl (fun y _ => by rw [hCoeff y])
    _ = (∑ y : ZMod 11, (if y=0 then (1 : K) else 0)*xi^(j*y).val) +
        ∑ y : ZMod 11, ((eps : K)*(c22R3QuadraticSign y : K))*xi^(j*y).val := by
      simp only [add_mul,Finset.sum_add_distrib]
    _ = _ := by
      rw [hAtZero,c22R3Gauss,Finset.mul_sum]
      simp only [mul_assoc]

/-- Same-root pullback on the original time keys, for an actual
quadratic sign class on the selected Paley frame. -/
theorem c22R2_actual_zero_iff_quadratic_time_equality {K : Type*} [Field K] [CharZero K]
    {xi : K} (hxi : IsPrimitiveRoot xi 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame xi a b)
    (eps : ℤ) (heps : eps ≠ 0) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (hSign : ∀ y ≠ 0, c22R2IntegerSign P.signClass y = eps*c22R3QuadraticSign y)
    (x : ZMod 11) :
    a x = 0 ↔ c22R3QuadraticSign (1-P.timeKey x) = c22R3QuadraticSign (-P.timeKey x) := by
  let j := 1-P.timeKey x
  let k := -P.timeKey x
  let c := P.commonScale x*((eps : K)*c22R3Gauss xi 1)
  have hc : c ≠ 0 := mul_ne_zero (P.commonScale_ne_zero hxi x)
    (mul_ne_zero (Int.cast_ne_zero.mpr heps) (c22_r3_gauss_one_ne_zero xi hxi))
  have hRead : (11 : K)*a x = c*((c22R3QuadraticSign j : K)-(c22R3QuadraticSign k : K)) := by
    have h := c22R2_scaled_signedSum_pullback hxi P x
    change (11 : K)*a x =
      P.commonScale x*(c22R2SignedSum xi P.signClass j - c22R2SignedSum xi P.signClass k) at h
    rw [c22R2_signedSum_of_literal_quadratic_signClass xi P.signClass eps hT0 hSign j,
      c22R2_signedSum_of_literal_quadratic_signClass xi P.signClass eps hT0 hSign k,
      c22_r3_gauss_eq_sign_mul xi j,c22_r3_gauss_eq_sign_mul xi k] at h
    rw [h]
    dsimp only [c]
    ring
  change a x = 0 ↔ c22R3QuadraticSign j = c22R3QuadraticSign k
  constructor
  · intro ha
    rw [ha,mul_zero] at hRead
    exact Int.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hRead.symm).resolve_left hc))
  · intro h
    rw [h,sub_self,mul_zero] at hRead
    exact (mul_eq_zero.mp hRead).resolve_left (by norm_num)

theorem c22R2_actual_large_support_card_seven_of_quadratic_signClass
    {K : Type*} [Field K] [CharZero K] {xi : K} (hxi : IsPrimitiveRoot xi 11)
    {a b : ZMod 11 → K} (P : C22R2PaleyFrame xi a b)
    (eps : ℤ) (heps : eps ≠ 0) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (hSign : ∀ y ≠ 0, c22R2IntegerSign P.signClass y = eps*c22R3QuadraticSign y) :
    (supportSites a).card = 7 := by
  let e := c22R2FiveSignTimeEquiv P
  let Z := (Finset.univ : Finset (ZMod 11)).filter (fun v =>
    c22R3QuadraticSign (1-v) = c22R3QuadraticSign (-v))
  have hZ : Z.card = 4 := by
    change ((Finset.univ : Finset (ZMod 11)).filter (fun v =>
      c22R3QuadraticSign (1-v) = c22R3QuadraticSign (-v))).card = 4
    rw [c22R2_quadratic_time_equality_sites]
    decide
  have hMap : (supportSites a).map e.toEmbedding = Zᶜ := by
    classical
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_map.mp hy
      change P.timeKey x = y at hxy
      refine Finset.mem_compl.mpr ?_
      intro h
      have hEq := (Finset.mem_filter.mp h).2
      have hz := (c22R2_actual_zero_iff_quadratic_time_equality hxi P eps heps hT0 hSign x).2
        (by simpa only [hxy] using hEq)
      exact (c22R2_mem_supportSites a x).mp hx hz
    · intro hy
      let x := e.symm y
      have hxy : P.timeKey x = y := e.apply_symm_apply y
      refine Finset.mem_map.mpr ⟨x,(c22R2_mem_supportSites a x).2 ?_,hxy⟩
      intro hx
      have hEq := (c22R2_actual_zero_iff_quadratic_time_equality hxi P eps heps hT0 hSign x).1 hx
      exact Finset.mem_compl.mp hy (Finset.mem_filter.mpr
        ⟨Finset.mem_univ y,by simpa only [hxy] using hEq⟩)
  calc
    (supportSites a).card = ((supportSites a).map e.toEmbedding).card := (Finset.card_map _).symm
    _ = (Zᶜ).card := congrArg Finset.card hMap
    _ = 7 := by rw [Finset.card_compl,ZMod.card,hZ]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
