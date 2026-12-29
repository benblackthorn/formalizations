module

public import Cyc22IntegralTraces

/-! The minority cubic is nonconstant on the three distinct physical roots. -/

public section

open
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Seven.Low
  renaming total_univ → field_total
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {U V : Keys} {u v w A B E J : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_recover

theorem Rows.active (h : Rows U V u v w A B E J) (hv : V.card = 3) : E ≠ 0 := by
  intro he
  have hs : V ⊆ {J ^ 7} := by
    intro x hx
    have hz := (h.small x).mp hx
    rw [he, zero_mul, zero_mul, sub_zero, zero_add] at hz
    apply Finset.mem_singleton.mpr
    rw [← hz, cube_recover]
  have hk := Finset.card_le_card hs
  rw [Finset.card_singleton, hv] at hk
  omega

theorem Rows.unit (h : Rows U V u v w A B E J)
    (hv : (1 : F) ∈ V ∨ (-1 : F) ∈ V) : 1 + E = J ∨ 1 + E = -J := by
  rcases hv with hx | hx
  · left
    linear_combination ((h.small _).mp hx)
  · right
    linear_combination -((h.small _).mp hx)

theorem Rows.complement (h : Rows U V u v w A B E J) (hu : U.card = 6) :
    ∃ k l m D : F, ∀ x ∈ Uᶜ, x ^ 5 + k * x ^ 3 + l * x ^ 2 + m * x + D = 0 := by
  have hc : (Uᶜ).card = 5 := by rw [Finset.card_compl, ZMod.card, hu]
  have hd : Disjoint U Uᶜ := by
    apply Finset.disjoint_left.mpr
    exact fun _ hs hr => (Finset.mem_compl.mp hr) hs
  have he : U ∪ Uᶜ = Finset.univ := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    exact em _
  have ht : total U + total (Uᶜ) = 0 := by
    rw [total, total, ← Finset.sum_union hd, he]
    exact field_total
  rw [h.centered, zero_add] at ht
  exact quintic hc ht

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
