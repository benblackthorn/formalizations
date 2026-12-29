module

public import Cyc22FactorialPrimeRank
public import Cyc22LiteralResidualEulerReindex
public import Cyc22LiteralResidualTransposeRank
import Cyc22OrbitComplementaryNullities
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators ComplexConjugate ComplexOrder
open Legendre.Kary.Signed.Laurent.FourierNewton

private noncomputable def c22OrbitFull (q : C22ProjectiveRoot) :
    Matrix (Fin 22) (Fin 22) ℂ :=
  fun i j => q.val ^ (i.val * j.val)

private theorem c22OrbitFull_symm (q : C22ProjectiveRoot) (i j : Fin 22) :
    c22OrbitFull q i j = c22OrbitFull q j i :=
  congrArg (fun n : ℕ => q.val ^ n) (Nat.mul_comm i.val j.val)

private theorem c22OrbitFull_entry (q : C22ProjectiveRoot) (i j : Fin 22) :
    c22OrbitFull q i j = (q.val ^ i.val) ^ j.val :=
  pow_mul q.val i.val j.val

private theorem c22OrbitAdj_symm (q : C22ProjectiveRoot) (i j : Fin 22) :
    (c22OrbitFull q).conjTranspose i j = (c22OrbitFull q).conjTranspose j i :=
  congrArg (fun z : ℂ => star z) (c22OrbitFull_symm q j i)

private theorem c22OrbitAdj_entry (q : C22ProjectiveRoot) (i j : Fin 22) :
    (c22OrbitFull q).conjTranspose i j = ((q.val ^ i.val)⁻¹) ^ j.val := by
  have hn : ‖q.val‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one q.property.pow_eq_one (by decide)
  change conj (q.val ^ (j.val * i.val)) = _
  rw [map_pow, ← Complex.inv_eq_conj hn, Nat.mul_comm j.val i.val,
    pow_mul, inv_pow q.val i.val]

private theorem c22Orbit_cross_sum (q : C22ProjectiveRoot) (i j : Fin 22) :
    (∑ k : Fin 22, ((q.val ^ i.val)⁻¹ * q.val ^ j.val) ^ k.val) =
      if i = j then 22 else 0 := by
  have hq : q.val ≠ 0 := q.property.ne_zero (by decide)
  by_cases h : i = j
  · subst j
    simp [pow_ne_zero i.val hq]
  have hn : (q.val ^ i.val)⁻¹ * q.val ^ j.val ≠ 1 := by
    intro he
    apply h
    apply Fin.ext
    apply q.property.pow_inj i.isLt j.isLt
    have hm := congrArg (fun z : ℂ => q.val ^ i.val * z) he
    simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero i.val hq), one_mul,
      mul_one] using hm.symm
  have hp : ((q.val ^ i.val)⁻¹ * q.val ^ j.val) ^ 22 = 1 := by
    have h22 (m : ℕ) : (q.val ^ m) ^ 22 = 1 := by
      rw [← pow_mul, Nat.mul_comm m 22, pow_mul, q.property.pow_eq_one, one_pow]
    rw [mul_pow, inv_pow, h22, h22, inv_one, one_mul]
  rw [ite_eq_right h, Fin.sum_univ_eq_sum_range
    (fun k => ((q.val ^ i.val)⁻¹ * q.val ^ j.val) ^ k) 22, geom_sum_eq hn,
    hp, sub_self, zero_div]

private theorem c22Orbit_adj_full (q : C22ProjectiveRoot) :
    (c22OrbitFull q).conjTranspose * c22OrbitFull q =
      (22 : ℂ) • (1 : Matrix (Fin 22) (Fin 22) ℂ) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : Fin 22, ((q.val ^ i.val)⁻¹ * q.val ^ j.val) ^ k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [c22OrbitAdj_entry, c22OrbitFull_symm q k j, c22OrbitFull_entry, mul_pow]
    _ = _ := by
      rw [c22Orbit_cross_sum]
      simp [Matrix.one_apply, smul_eq_mul, mul_ite]

private theorem c22Orbit_full_adj (q : C22ProjectiveRoot) :
    c22OrbitFull q * (c22OrbitFull q).conjTranspose =
      (22 : ℂ) • (1 : Matrix (Fin 22) (Fin 22) ℂ) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : Fin 22, ((q.val ^ j.val)⁻¹ * q.val ^ i.val) ^ k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [c22OrbitFull_entry, c22OrbitAdj_symm q k j, c22OrbitAdj_entry, mul_pow,
        mul_comm]
    _ = _ := by
      rw [c22Orbit_cross_sum]
      simp [Matrix.one_apply, smul_eq_mul, mul_ite, eq_comm]

/-- Same-q complementary corank, before the cardinality minimum is taken. -/
theorem c22OrderedFourierMinor_complementary_corank (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) =
      ((Vᶜ).card : ℤ) - ((c22OrderedFourierMinor q Vᶜ Uᶜ).rank : ℤ) := by
  have h := c22Orbit_complementary_nullities _ _ (c22Orbit_adj_full q)
    (c22Orbit_full_adj q) U V
  have hA : c22OrbitRect (c22OrbitFull q) V U =
      (c22OrderedFourierMinor q U V).transpose := by
    apply Matrix.ext
    intro i j
    change c22OrbitFull q i.val j.val = c22OrderedFourierMinor q U V j i
    exact (c22OrbitFull_symm q i.val j.val).trans
      (c22OrderedFourierMinor_entry q U V j i).symm
  have hB : c22OrbitRect (c22OrbitFull q).conjTranspose Uᶜ Vᶜ =
      (c22OrderedFourierMinor q Vᶜ Uᶜ).conjTranspose := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun z : ℂ => star z) (c22OrderedFourierMinor_entry q Vᶜ Uᶜ j i).symm
  rw [hA, hB, Matrix.rank_transpose, Matrix.rank_conjTranspose] at h
  exact h

theorem c22LiteralResidualSignedDeficit_swap (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    c22LiteralResidualSignedDeficit q (U,V) = c22LiteralResidualSignedDeficit q (V,U) := by
  simp only [c22LiteralResidualSignedDeficit]
  rw [(c22OrderedFourierMinor_rank_swap q U V).symm,
    Nat.add_comm V.card U.card, min_comm V.card U.card]

private theorem c22Orbit_sign_compl (U : Finset (Fin 22)) :
    (-1 : ℤ) ^ (Uᶜ).card = (-1 : ℤ) ^ U.card := by
  have h : (-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (-1 : ℤ) ^ (Uᶜ).card * ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) := by
      rw [h, mul_one]
    _ = _ := by
      rw [← mul_assoc, ← pow_add, Finset.card_compl_add_card, Fintype.card_fin,
        show (-1 : ℤ) ^ 22 = 1 from by decide, one_mul]

private theorem c22Orbit_signed_compl_le (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) (h : U.card ≤ V.card) :
    c22LiteralResidualSignedDeficit q (U,V) = c22LiteralResidualSignedDeficit q (Vᶜ,Uᶜ) := by
  have hc : (Vᶜ).card ≤ (Uᶜ).card := by
    rw [Finset.card_compl, Finset.card_compl]
    exact Nat.sub_le_sub_left h _
  simp only [c22LiteralResidualSignedDeficit]
  rw [min_eq_left h, min_eq_left hc, c22OrderedFourierMinor_complementary_corank,
    pow_add, pow_add, c22Orbit_sign_compl, c22Orbit_sign_compl, mul_comm
      ((-1 : ℤ) ^ U.card) ((-1 : ℤ) ^ V.card)]

/-- Original complementary involution; in particular it does not replace
the omitted-coordinate mask by the selected-coordinate mask alone. -/
theorem c22LiteralResidualSignedDeficit_complementSwap (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    c22LiteralResidualSignedDeficit q (U,V) = c22LiteralResidualSignedDeficit q (Vᶜ,Uᶜ) := by
  rcases le_total U.card V.card with h | h
  · exact c22Orbit_signed_compl_le q U V h
  · exact (c22LiteralResidualSignedDeficit_swap q U V).trans
      ((c22Orbit_signed_compl_le q V U h).trans
        (c22LiteralResidualSignedDeficit_swap q Uᶜ Vᶜ))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
