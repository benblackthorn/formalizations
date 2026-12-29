module

public import Cyc22DigitsLabelCentralFlatJetCoordinate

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

variable {y t : Labels} {u v : F} {N : Keys}

/-- One row coordinate for both triples. Equal means allow
the first triple to be framed. Unequal means fix the scale. -/
theorem trim_both (hy : Clean y) (ht : Clean t) :
    ∃ (b : F) (y' t' : Labels), b ≠ 0 ∧ Trimmed y' t' ∧
      Sites (changeThree (mean y) b y') = Sites y ∧
      Sites (changeThree (mean y) b t') = Sites t := by
  by_cases he : mean t = mean y
  · obtain ⟨e,b,hb,hyb⟩ := seed_exists hy
    have h₀ : mean (pull (mean y) b t) = 0 := pull_mean hb (by rw [he,mul_zero,add_zero])
    have hc : seedRow e = straight 1 ∨ seedRow e = skewBase := by
      cases e
      · exact Or.inr rfl
      exact Or.inl rfl
    refine ⟨b,seedRow e,pull (mean y) b t,hb,?_,hyb,congrArg Sites (pull_back _ hb t)⟩
    exact ⟨(seed_spec e).1,pull_clean _ hb ht,(seed_spec e).2.1,Or.inl ⟨h₀,hc⟩⟩
  let b := mean t - mean y
  have hb : b ≠ 0 := sub_ne_zero.mpr he
  have h₀ : mean (pull (mean y) b y) = 0 := pull_mean hb (by rw [mul_zero,add_zero])
  have h₁ : mean (pull (mean y) b t) = 1 := pull_mean hb (by unfold b; ring)
  exact ⟨b,pull (mean y) b y,pull (mean y) b t,hb,
    ⟨pull_clean _ hb hy,pull_clean _ hb ht,h₀,Or.inr h₁⟩,
    congrArg Sites (pull_back _ hb y),congrArg Sites (pull_back _ hb t)⟩

/-- The signed word transports first, so all necessary jets
are taken in the same normalized chart, with no derivative
transformation assumption. -/
theorem forced_pin (q : C22ProjectiveRoot) (m : InBand u v N)
    (hl : 3 ≤ N.card) (hy : Clean y) (ht : Clean t)
    (hz : signedBorder N y t u v = 0) :
    N = cutSet u v ∨ N = cutSet v u := by
  obtain ⟨b,y',t',hb,f,ey,et⟩ := trim_both hy ht
  have hd := sub_ne_zero.mpr m.apart.symm
  have ha := chart_band (reverse_band m)
  have hc : 3 ≤ (chart v u N).card := by rw [chart_card m.apart.symm]; exact hl
  apply reverse_cut m.apart
  apply normalized_cut q f ha.vn ha.un hc ha.upper
  apply normalized_border (u := u) hd (mean y) hb f.hy f.ht ey et
  rw [reverse_restore m.apart,show u+(v-u) = v by ring]
  exact hz

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
