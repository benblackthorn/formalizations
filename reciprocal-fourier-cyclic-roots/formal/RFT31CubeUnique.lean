module

public import RFT31CubeBill
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

variable {u c t : ℂ}

theorem no_second (hu : IsPrimitiveRoot u 3) (e : Packet s) (he : bill hu e = 1)
    (ht : t ∈ classes e) (hn : sector e t ≠ 0) (hc : c ∈ classes e)
    (hne : c ≠ t) : sector e c = 0 := by
  by_contra hp
  have hh : ({c,t} : Finset ℂ) ⊆ classes e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hc
    · obtain rfl := Finset.mem_singleton.mp hz
      exact ht
  have hb : ∑ z ∈ ({c,t} : Finset ℂ), charge hu e z ≤ bill hu e :=
    Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ hj _ => (charge_spec hu e hj).1)
  rw [Finset.sum_pair hne, he] at hb
  have hm := charge_pos hu e hc hp
  have hk := charge_pos hu e ht hn
  omega

/-- Other sectors may have many occurrences. Their *values* must vanish. -/
theorem unit_bill (hu : IsPrimitiveRoot u 3) (e : Packet s)
    (h : value e ≠ 0) (he : bill hu e = 1) :
    mass (value e) = 1 ∧ signedColor s (value e) := by
  obtain ⟨t, ht, hn⟩ := active e h
  have hp := charge_pos hu e ht hn
  have hb := charge_le hu e ht
  have h1 : charge hu e t = 1 := by omega
  have hz := (charge_spec hu e ht).2
  rw [h1, Int.cast_one] at hz
  have hv : value e = sector e t := by
    rw [← sector_sum]
    refine Finset.sum_eq_single t ?_ (fun h => (h ht).elim)
    exact fun _ hc hne => no_second hu e he ht hn hc hne
  rw [hv]
  exact ⟨hz, sector_color hu e ht hz⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
