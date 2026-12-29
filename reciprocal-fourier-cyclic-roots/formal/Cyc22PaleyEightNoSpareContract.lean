module

public import Cyc22PaleyEightNoSpareCommon

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {T : Keys} {Q S : Signal} {x w : ℂ}

theorem contract (h : Combination q T Q w) (v : ∀ i ∈ T, Cost q x (Q i)) :
    Cost q x w := by
  obtain ⟨f,hf,rfl⟩ := h
  have c (L : Finset T) : Cost q x (∑ i ∈ L, f i * Q i) := by
    induction L using Finset.induction_on with
    | empty => exact ⟨0,map_zero _,by rw [Finset.sum_empty,map_zero,mul_zero]⟩
    | @insert i L hi ih =>
      obtain ⟨a,ha,ea⟩ := v i i.property
      obtain ⟨b,hb,eb⟩ := hf i
      obtain ⟨r,hr,er⟩ := ih
      refine ⟨conv b a + r,by rw [map_add,mass_conv,eb,hr,zero_mul,add_zero],?_⟩
      rw [Finset.sum_insert hi,map_add,price_conv,hb,ea,er]
      ring
  exact c Finset.univ

/-- Three arbitrary missing row sites suffice. The eight signed zeros
need not determine S directly: all eight prescribed values are integral
multiples of twice the same nonzero time sample S(t). -/
theorem even_eight_values {R : Keys} {t : F} (hr : R.card ≤ 8) (ht : T.card = 8)
    (hs : Within R S) (h : S t ≠ 0)
    (v : ∀ i ∈ T, Cost q (2*S t) (ft q S i)) : False := by
  have hu₀ : 3 ≤ (Rᶜ).card := by rw [Finset.card_compl,ZMod.card]; omega
  have hz₀ : (Tᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨M,hm,hm'⟩ := Finset.exists_subset_card_eq hu₀
  obtain ⟨y,hy,ey⟩ := pack_three hm'
  obtain ⟨z,hz,ez⟩ := pack_three hz₀
  have u : ∀ i, S (y i) = 0 := by
    intro i
    have ha := in_sites y i
    rw [ey] at ha
    exact Classical.byContradiction fun e => Finset.mem_compl.mp (hm ha) (hs (y i) e)
  have k := (eight_missing q hz ez u).all ez
  exact obstruction (negative_clean hy) hz.1 hz.2.1 hz.2.2
    (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) h) rfl (contract (linear_inverse t k) v)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
