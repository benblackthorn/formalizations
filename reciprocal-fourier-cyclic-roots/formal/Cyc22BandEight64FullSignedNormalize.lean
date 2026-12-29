module

import Cyc22BandEight64FullSignedScale
public import Cyc22BandEight64FullSignedColumns
public import Cyc22BandEight64FullSignedCompare
public import Cyc22BandEight64NoHoleNativeFourJets
import Cyc22BandEight64FullSignedCoverEqual
import Cyc22BandEight64FullSignedCoverUnequal

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {U V : Shore} {a : Fin 2}

private theorem key_data (L : Orders U V a) (d : K) (hd : d ≠ 0)
    (v2 : doubles V ≤ 2) :
    (evenSet (scaled L d)).card = 4 ∧ (oddSet (scaled L d)).card = 4 ∧
    (evenSet (scaled L d) ∩ oddSet (scaled L d)).card ≤ 2 := by
  have p : (keys V 0).card = 4 := by simpa using (Fintype.card_congr L.P).symm
  have n : (keys V (opp 0)).card = 4 := by simpa using (Fintype.card_congr L.N).symm
  have inter := (ConstantRows.oriented_sizes V 0).2.2
  rw [scaled_even L d hd,mount_card _ _ hd] at p
  rw [show opp (0 : Fin 2) = 1 by decide,scaled_odd L d hd,mount_card _ _ hd] at n
  rw [show opp (0 : Fin 2) = 1 by decide,scaled_even L d hd,scaled_odd L d hd,
    mount_inter _ _ hd,mount_card _ _ hd] at inter
  exact ⟨p,n,inter.le.trans v2⟩

private theorem key_sums (L : Orders U V a) (d : K) (hd : d ≠ 0)
    (p : (evenSet (scaled L d)).card = 4) (n : (oddSet (scaled L d)).card = 4) :
    (∑ y ∈ evenSet (scaled L d),y) = 0 ∧
      d * (∑ y ∈ oddSet (scaled L d),y) = sumGap V := by
  have hp := mount_sum L.center d hd _ p
  have hn := mount_sum L.center d hd _ n
  rw [← scaled_even L d hd,L.center_sum] at hp
  rw [← scaled_odd L d hd,L.center_sum] at hn
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination -hp
  · unfold sumGap
    linear_combination -hn

/-- Read both physical half-column sets at the same scale. Apply the
signed leading relation to the original row slots; injectivity is
needed within each row block, never across column layers. -/
theorem scaled_leading (L : Orders U V a) (q : C22ProjectiveRoot)
    (d : K) (hd : d ≠ 0) (zero : (L.signed q).det = 0) :
    (signedLeading (scaled L d)).det = 0 := by
  have eq := compare_bank L q d hd (fun i => (L.x i).val) (fun j => (scaled L d j).val)
    (by simp only [ZMod.natCast_zmod_val]; rfl)
    (by simpa only [ZMod.natCast_zmod_val] using L.dyad)
    (by simp only [ZMod.natCast_zmod_val])
    (by simp only [ZMod.natCast_zmod_val])
  exact signed_leading_zero (unit_primitive L q d hd) L.x (scaled L d)
    L.long_injective L.short_injective (eq.1.mp zero)

/-- First center the even layer. For unequal sums the scale is fixed
by the gap. For equal sums a free scalar orbit must be chosen; all
equalities below retain the ordered layer labels. -/
theorem canonical_columns (L : Orders U V a) (q : C22ProjectiveRoot)
    (v2 : doubles V ≤ 2) (zero : (L.signed q).det = 0) :
    ∃ k : Fin 37, ∃ d : K, d ≠ 0 ∧ evenSet (scaled L d) = left k ∧
      oddSet (scaled L d) = right k := by
  let s : K := if sumGap V = 0 then 1 else sumGap V
  have hs : s ≠ 0 := by
    by_cases h : sumGap V = 0 <;> simp [s,h]
  obtain ⟨p,n,inter⟩ := key_data L s hs v2
  obtain ⟨ep,en⟩ := key_sums L s hs p n
  obtain ⟨same,other⟩ := leading_cut (scaled L s) (scaled_leading L q s hs zero) p n ep
  obtain ⟨k,e,he,pe,ne⟩ :
      ∃ k : Fin 37, ∃ e : K, e ≠ 0 ∧ evenSet (scaled L s) = mount 0 e (left k) ∧
        oddSet (scaled L s) = mount 0 e (right k) := by
    by_cases h : sumGap V = 0
    · have z : (∑ y ∈ oddSet (scaled L s),y) = 0 := by
        apply mul_left_cancel₀ hs
        rw [en,mul_zero,h]
      exact centered_columns p n ep z inter (same z)
    · have one : (∑ y ∈ oddSet (scaled L s),y) = 1 := by
        apply mul_left_cancel₀ hs
        rw [en,mul_one]
        exact (ite_eq_right h).symm
      exact shifted_columns p n ep one inter (other one)
  have d := mul_ne_zero hs he
  refine ⟨k,s*e,d,mount_injective L.center (s*e) d ?_,mount_injective L.center (s*e) d ?_⟩
  · rw [← scaled_even L (s*e) d,scaled_even L s hs,pe,mount_comp]
  · rw [← scaled_odd L (s*e) d,scaled_odd L s hs,ne,mount_comp]

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
