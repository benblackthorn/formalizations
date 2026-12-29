module

public import Cyc22ZeroRepeatNonconstantAffineCut
public import Cyc22ZeroRepeatActualFrameGradeTwoReadback

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Matrix Polynomial
open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

/-- Mean of exactly the current five physical nodes, with unchanged order. -/
@[expose] def fiveMean (r : Fin 5 → K) : K := (∑ i, r i)/5

private theorem fiveMean_zero (r : Fin 5 → K) :
    (∑ i, centeredKeys r (fiveMean r) i) = 0 := by
  simp only [centeredKeys,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,fiveMean]
  field_simp [(by decide : (5 : K) ≠ 0)]; ring

private theorem append_sum (N : Finset K) (i j l : K)
    (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hN : N = {i,j,l}) :
    i+j = (∑ k ∈ N, k)-l := by
  rw [hN]
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,hi,hil,hjl,
    or_false,not_false_eq_true,Finset.sum_singleton]
  ring

/-- One genuine uncentered-pair grade 0/1 calibration, for arbitrary original
width-eight C,N. No coset, level, or ConstantColumns hypotheses are used. -/
theorem calibrate_original_pair_11_12 (C N : Finset K) (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥((C∪N)ᶜ)) (r : Fin 5 → K) (hr : Function.Injective r)
    (i j l oC δ y : K) (hy : y ≠ 0)
    (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hN : N = {i,j,l}) :
    let H : Fin 3 → K := fun k => (h k).val
    let oR := fiveMean r
    let G := 200+oR*(∑ k, H k)-δ*(∑ k ∈ N, k)+δ*oC
    let S := -8*y*(Matrix.vandermonde r).det*(Matrix.vandermonde H).det*
      (288 : K)⁻¹*commonKeyWeight (C∪N)ᶜ i j l
    let P := expPairMainAfter r H (oR+δ+y) (oR+δ-y) i j
    S ≠ 0 ∧ P.coeff 11 = S*physicalOmissionWeight C N l ∧
      P.coeff 12 = (S*physicalOmissionWeight C N l)*(G+δ*(l-oC)) := by
  let H : Fin 3 → K := fun k => (h k).val
  let m := fiveMean (pairedLongLabels H i j)
  have raw := actual_original_pair_grades r H i j l (∑ k ∈ N, k) (fiveMean r) m oC δ y
    (fiveMean_zero r) (fiveMean_zero (pairedLongLabels H i j)) (append_sum N i j l hi hil hjl hN)
  obtain ⟨nz,read⟩ := centered_physical_main_leading_weight C N sep h r hr i j l y
    (fiveMean r) m hi hil hjl hN hy rfl rfl leading_read
  refine ⟨nz,raw.1.trans read,?_⟩
  exact raw.2.1.trans (congrArg (fun t => t*(200+fiveMean r*(∑ k,H k)-
    δ*(∑ k ∈ N,k)+δ*oC+δ*(l-oC))) read)

/-- Same physical paired coefficients at absolute 11 and 12, with the
one common nonzero scale proved rather than passed as a premise. -/
theorem nonconstant_cut_of_ordered_exp_pairs
    (C N : Finset K) (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥((C∪N)ᶜ)) (r : Fin 5 → K) (hr : Function.Injective r)
    (x y z oC δ ygap : K) (hgap : ygap ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hN : N = {x,y,z})
    (nonconstant : ¬ ∃ v : K, ∀ t ∈ N, keyRootValue C t = v)
    (zero :
      let H : Fin 3 → K := fun k => (h k).val
      let oR := fiveMean r
      let P := expPairedMainAfter r H (![x,y,z] : Fin 3 → K) (oR+δ+ygap) (oR+δ-ygap)
      P.coeff 11 = 0 ∧ P.coeff 12 = 0) :
    δ = 0 ∧ ∃ u v : K, u ≠ 0 ∧ ∀ t ∈ N, keyRootValue C t = u*t+v := by
  let H : Fin 3 → K := fun k => (h k).val
  let oR := fiveMean r
  let G := 200+oR*(∑ k, H k)-δ*(∑ k ∈ N, k)+δ*oC
  let S := -8*ygap*(Matrix.vandermonde r).det*(Matrix.vandermonde H).det*
      (288 : K)⁻¹*commonKeyWeight (C∪N)ᶜ x y z
  have hn1 : N = {x,z,y} := by rw [hN]; ext t; simp [or_comm]
  have hn2 : N = {y,z,x} := by rw [hN]; ext t; simp [or_left_comm,or_comm]
  have g0 := calibrate_original_pair_11_12 C N sep h r hr x y z oC δ ygap
    hgap hxy hxz hyz hN
  have g1 := calibrate_original_pair_11_12 C N sep h r hr x z y oC δ ygap
    hgap hxz hxy hyz.symm hn1
  have g2 := calibrate_original_pair_11_12 C N sep h r hr y z x oC δ ygap
    hgap hyz hxy.symm hxz.symm hn2
  dsimp only at g0 g1 g2
  rw [commonKeyWeight_swap_last] at g1
  rw [commonKeyWeight_cycle] at g2
  exact nonconstant_affine_and_midpoint_of_absolute_grades C N sep x y z oC δ S G
    hxy hxz hyz hN g0.1 nonconstant r H oR ygap ⟨g0.2,g1.2,g2.2⟩ zero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
