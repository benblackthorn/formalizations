module

public import Cyc22BandEightConstantRowsImage

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → rowAffine

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (opp)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (Pairs Row)

attribute [local instance] primeFact
attribute [local irreducible] rowsOne rowsTwo rows

private theorem rowAffine_sub (c u x y : K) :
    rowAffine c u x - rowAffine c u y = u*(x-y) := by
  unfold rowAffine
  ring

private theorem across_affine (c u a b : K) (hu : u ≠ 0) :
    (across a b).image (rowAffine c u) = across (rowAffine c u a) (rowAffine c u b) := by
  ext x
  rw [Finset.mem_image, across_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have he := across_iff.mp ht
    rw [rowAffine_sub, rowAffine_sub, mul_pow, mul_pow, he, mul_neg]
  · intro h
    let t := (x-c)/u
    have hit : rowAffine c u t = x := by
      dsimp [rowAffine,t]
      field_simp [hu]; ring
    rw [← hit, rowAffine_sub, rowAffine_sub, mul_pow, mul_pow, ← mul_neg] at h
    exact ⟨t,across_iff.mpr (mul_left_cancel₀ (pow_ne_zero _ hu) h),hit⟩

private theorem across_seed :
    across (-4 : K) 4 = ({0,1,-1,2,-2} : Finset K) := by decide

/-- The necessary A-shape becomes the literal original across predicate, with its
two particular physical minority endpoints and an independent row affine frame. -/
theorem original_rows_of_affine_A {U : Shore} (a : Fin 2)
    (p : Pairs) (c u : K) (hu : u ≠ 0)
    (hm : keys U (opp a) = p.val)
    (hp : p.val = {rowAffine c u (-4), rowAffine c u 4})
    (hZ : (keys U a)ᶜ = ({0,1,-1,2,-2} : Finset K).image (rowAffine c u)) :
    U ∈ rows := by
  have ne : rowAffine c u (-4) ≠ rowAffine c u 4 := by
    intro eq
    have z : rowAffine c u (-4)-rowAffine c u 4 = 0 := sub_eq_zero.mpr eq
    rw [rowAffine_sub] at z
    exact (by decide : (-4 : K)-4 ≠ 0) ((mul_eq_zero.mp z).resolve_left hu)
  apply mem_rows.mpr
  refine ⟨(a,p),hm,rowAffine c u (-4),rowAffine c u 4,ne,hp,Or.inr ?_⟩
  rw [hZ, ← across_seed, across_affine c u _ _ hu]

/-- The necessary P-shape must have its centered origin equal to one actual
minority endpoint, not only set size or a coincidentally equal affine class. -/
theorem original_rows_of_centered_P {U : Shore} (a : Fin 2)
    (p : Pairs) (c b s : K) (hcb : c ≠ b) (hs : s = 1 ∨ s = -1)
    (hm : keys U (opp a) = p.val)
    (hp : p.val = {c,b}) (hZ : (keys U a)ᶜ = level c s) :
    U ∈ rows := by
  exact mem_rows.mpr ⟨(a,p),hm,c,b,hcb,hp,Or.inl ⟨s,hs,hZ⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
