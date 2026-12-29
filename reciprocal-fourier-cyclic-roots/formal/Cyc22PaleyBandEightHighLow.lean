module

public import Cyc22PaleyBandEightHighTable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

variable {K H : Keys}

/-- Test with the monic quadratic vanishing on the other two physical holes. -/
theorem isolate_three (hc : H.card = 3) (w : ↥H → F)
    (he : ∀ j : ℕ, j < 3 → (∑ t : ↥H, t.val^j*w t) = 0) (x : ↥H) : w x = 0 := by
  have h₂ : (H.erase x.val).card = 2 := by rw [Finset.card_erase_of_mem x.property,hc]
  obtain ⟨a,b,_,ht⟩ := Finset.card_eq_two.mp h₂
  have hne : x.val ∉ ({a,b}:Keys) := ht ▸ Finset.notMem_erase x.val H
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hne
  have hg : (∑ t : ↥H, (t.val-a)*(t.val-b)*w t) = 0 := by
    calc
      _ = (∑ t : ↥H, t.val^2*w t) - (a+b)*(∑ t : ↥H, t.val^1*w t)
          + a*b*(∑ t : ↥H, t.val^0*w t) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by simp only [he 2 (by decide),he 1 (by decide),
        he 0 (by decide),mul_zero,sub_zero,add_zero]
  rw [Finset.sum_eq_single x] at hg
  · exact (mul_eq_zero.mp hg).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hne.1) (sub_ne_zero.mpr hne.2))
  · intro t _ htx
    have hh : t.val ∈ H.erase x.val :=
      Finset.mem_erase.mpr ⟨fun h => htx (Subtype.ext h),t.property⟩
    rw [ht] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with e|e <;> rw [e] <;> simp
  · exact fun h => (h (Finset.mem_univ x)).elim

/-- Bounded index assigned to a hole by the chosen enumeration. -/
@[expose] def holeSlot (hh : H.card = 3) (t : ↥H) : Fin 4 :=
  ⟨(H.equivFin t).val,by have h := (H.equivFin t).isLt; omega⟩

theorem holeSlot_hits (hh : H.card = 3) {j : ℕ} (hj : j < 3) :
    ∃ i, (holeSlot hh i).val = j := by
  let v : Fin H.card := ⟨j,by omega⟩
  refine ⟨H.equivFin.symm v,?_⟩
  simp only [holeSlot,Equiv.apply_symm_apply,v]

theorem three_low (u : IntegralDual K) (hk : K.card = 4)
    (hh : H.card = 3) (N : Keys) : (stripTable u H N).solitary (holeSlot hh) := by
  intro w hw
  refine isolate_three hh w ?_
  intro j hj
  obtain ⟨i,hi⟩ := holeSlot_hits hh hj
  have he := hw i
  change (∑ t : ↥H, atInt (0 : F) (row u (holeSlot hh i).val t.val) * w t) = 0 at he
  rw [hi] at he
  exact unscale_moment u (by omega) w he

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
