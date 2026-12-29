module

import Cyc22PaleyEightNoSpareSurplus
public import Cyc22DigitsLabelCentralFlatJetRename
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v d b : F} {y t y' t' : Labels} {N : Keys}

theorem negative_sites (x : Labels) :
    Sites (-x) = (Sites x).image (fun r => -r) := by
  simp [Sites,Finset.image_insert]

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.EightField.NoSpare
  renaming negative_clean → clean_minus

theorem scaled_pair (n : ℤ) (g a : CoeffRow) :
    pairWith (fun i => n*g i) a = n*pairWith g a := by
  simp only [pair_eval,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem renamed_cross (h : Renamed y' y) (k : Renamed (-t') (-t)) (u v : F) :
    ∃ n : ℤ, ∀ (g : CoeffRow) (i j : F),
      pairWith g (crossed y' t' u v i j) = n * pairWith g (crossed y t u v i j) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a*b,fun g i j => ?_⟩
  rw [crossed,crossed,nested_pair,nested_pair,ha]
  have hs :
      (fun r => pairWith (fun s => g (r+s)) (orbit (-t') v i j)) =
        (fun r => b*pairWith (fun s => g (r+s)) (orbit (-t) v i j)) :=
    funext fun r => hb (fun s => g (r+s)) v i j
  rw [hs,scaled_pair,mul_assoc]

/-- Both signs are constant on every frequency pair. No
choice of orientation is made by comparing a numeric result. -/
theorem rename_zero (hy : Clean y') (ht : Clean t') (ey : Sites y' = Sites y)
    (et : Sites t' = Sites t) (h : signedBorder N y t u v = 0) :
    signedBorder N y' t' u v = 0 := by
  have en : Sites (-t') = Sites (-t) := by rw [negative_sites,negative_sites,et]
  obtain ⟨n,hn⟩ := renamed_cross (rename_sites hy ey)
    (rename_sites (clean_minus ht) en) u v
  funext x
  have hm : pairWith (spot x) (signedBorder N y' t' u v) =
      n * pairWith (spot x) (signedBorder N y t u v) := by
    simp only [signedBorder,map_sum,multiple_at,Finset.mul_sum,hn]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [← read_all (signedBorder N y' t' u v) x,hm,h,map_zero,mul_zero]; rfl

/-- Two independent orderings, one common row move and one
common frequency move, on the two physical signs. -/
theorem normalized_border (hd : d ≠ 0) (h : F) (hb : b ≠ 0)
    (hy : Clean y') (ht : Clean t')
    (ey : Sites (changeThree h b y') = Sites y)
    (et : Sites (changeThree h b t') = Sites t)
    (he : signedBorder (changeKeys u d N) y t u (u+d) = 0) :
    signedBorder N y' t' 0 1 = 0 :=
  move_border_zero u hd h hb
    (rename_zero (move_clean h hb hy) (move_clean h hb ht) ey et he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
