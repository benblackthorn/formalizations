module

public import Cyc22BandEightConstantLowMoments

import Cyc22BandEightConstantColumnsMean

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

noncomputable section

namespace BandEight.ConstantRows

attribute [local instance] primeFact

/-- The second centered power sum vanishes under the same actual coset
dilation as the first. No listing of the five roots is needed. -/
theorem centered_square_sum (o eps : K) :
    (∑ x ∈ level o eps, (x-o)^2) = 0 := by
  obtain ⟨d, hd5, hd1⟩ := ConstantColumns.dilation
  have nd : d ≠ 0 := by
    intro e
    rw [e] at hd5
    simp at hd5
  have nd2 : d^2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with e | e
    · exact hd1 e
    · exact (by decide : ¬ ((-1 : K)^5 = 1)) (e ▸ hd5)
  let f : K → K := fun x => o+d*(x-o)
  have read (x : K) : f x-o = d*(x-o) := by dsimp [f]; ring
  have inj : Function.Injective f := by
    intro x y h
    have eq : d*(x-o) = d*(y-o) := by rw [← read, ← read, h]
    have centered := mul_left_cancel₀ nd eq
    exact (sub_add_cancel x o).symm.trans
      ((congrArg (fun t : K => t+o) centered).trans (sub_add_cancel y o))
  have same : (level o eps).image f = level o eps := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rw [level_iff, read, mul_pow, hd5, one_mul, level_iff.mp hu]
    · exact le_of_eq (Finset.card_image_of_injective _ inj).symm
  let t := ∑ x ∈ level o eps, (x-o)^2
  have fixed : t = d^2*t := by
    calc
      t = ∑ x ∈ (level o eps).image f, (x-o)^2 := by rw [same]
      _ = ∑ x ∈ level o eps, (f x-o)^2 := by rw [Finset.sum_image inj.injOn]
      _ = _ := by
        rw [show t = ∑ x ∈ level o eps, (x-o)^2 from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [read, mul_pow]
  have e : (d^2-1)*t = 0 := by rw [sub_mul, one_mul, ← fixed, sub_self]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr nd2)

/-- Recover the other two actual opposite-coset keys, at the same original
center. Their centered product is the nonzero scale factor's root part. -/
theorem opposite_scale {V : Shore} (hV : V ∈ ConstantColumns.columns) :
    ∃ beta : Fin 2, ∃ o eps x y z d e : K,
      keys V beta = level o eps ∧ keys V (opp beta) = {x,y,z} ∧
      level o (-eps) \ keys V (opp beta) = {d,e} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (((x-o)+(y-o)+(z-o))^2 -
        ((x-o)*(y-o)+(x-o)*(z-o)+(y-o)*(z-o)))*(-2*eps) ≠ 0 := by
  obtain ⟨beta,o,eps,sign,mc,sub,h3⟩ := ConstantColumns.mem_columns.mp hV
  obtain ⟨x,y,z,hxy,hxz,hyz,xyz⟩ := Finset.card_eq_three.mp h3
  have oppsign : -eps = 1 ∨ -eps = -1 := by
    rcases sign with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hcard : (level o (-eps) \ keys V (opp beta)).card = 2 := by
    rw [Finset.card_sdiff_of_subset sub, level_size o oppsign, h3]
  obtain ⟨d,e,hde,de⟩ := Finset.card_eq_two.mp hcard
  have hd : d ∈ level o (-eps) \ keys V (opp beta) := by rw [de]; simp
  have he : e ∈ level o (-eps) \ keys V (opp beta) := by rw [de]; simp
  have absent_d := (Finset.mem_sdiff.mp hd).2
  have absent_e := (Finset.mem_sdiff.mp he).2
  have hx : x ∈ keys V (opp beta) := by rw [xyz]; simp
  have hy : y ∈ keys V (opp beta) := by rw [xyz]; simp
  have hz : z ∈ keys V (opp beta) := by rw [xyz]; simp
  have hxd : x ≠ d := fun q => absent_d (q ▸ hx)
  have hyd : y ≠ d := fun q => absent_d (q ▸ hy)
  have hzd : z ≠ d := fun q => absent_d (q ▸ hz)
  have hxe : x ≠ e := fun q => absent_e (q ▸ hx)
  have hye : y ≠ e := fun q => absent_e (q ▸ hy)
  have hze : z ≠ e := fun q => absent_e (q ▸ hz)
  have full : level o (-eps) = {x,y,z,d,e} := by
    rw [← Finset.sdiff_union_of_subset sub, de, xyz]
    ext t
    simp [or_left_comm, or_comm]
  have first := ConstantColumns.centered_sum o (-eps)
  have squares := centered_square_sum o (-eps)
  rw [full] at first squares
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hxy, hxz,
    hyz, hxd, hyd, hzd, hxe, hye, hze, hde, or_false, not_false_eq_true,
    Finset.sum_singleton] at first squares
  have linear : (x-o)+(y-o)+(z-o)+(d-o)+(e-o) = 0 := by
    linear_combination first
  have quadratic :
      (x-o)*(y-o)+(x-o)*(z-o)+(y-o)*(z-o) +
        ((x-o)+(y-o)+(z-o))*((d-o)+(e-o))+(d-o)*(e-o) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (by decide : (2 : K) ≠ 0)
    linear_combination ((x-o)+(y-o)+(z-o)+(d-o)+(e-o))*linear - squares
  have eps_nz : -eps ≠ 0 := by rcases oppsign with h | h <;> rw [h] <;> decide
  have dn : d-o ≠ 0 := by
    intro t
    have rd := level_iff.mp (Finset.mem_sdiff.mp hd).1
    exact eps_nz (rd.symm.trans (by rw [t, zero_pow (by decide : (5 : ℕ) ≠ 0)]))
  have en : e-o ≠ 0 := by
    intro t
    have re := level_iff.mp (Finset.mem_sdiff.mp he).1
    exact eps_nz (re.symm.trans (by rw [t, zero_pow (by decide : (5 : ℕ) ≠ 0)]))
  have vn : (-2*eps : K) ≠ 0 := by rcases sign with rfl | rfl <;> decide
  exact ⟨beta, o, eps, x, y, z, d, e, mc, xyz, de, hxy, hxz, hyz,
    scale_from_other_two (x-o) (y-o) (z-o) (d-o) (e-o) (-2*eps)
      linear quadratic dn en vn⟩

end BandEight.ConstantRows

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
