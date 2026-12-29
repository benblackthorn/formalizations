module

public import Cyc22RestReciprocal

/-! Coefficient equations beginning at degree zero, with the exact two signs. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Normalized digit relations with opposite factors on bright and shadow sites. -/
structure Sheets (a b : F) (f g : Digits) : Prop where
  gauge : ∀ j : ℕ, j ≤ 4 → g j 2 = if j = 0 then 1 else 0
  plus : ∀ j : ℕ, j ≤ 4 → ∀ t ∈ bright a b,
    view (f j) (6+j) t = 5*view (g j) (3+j) t
  minus : ∀ j : ℕ, j ≤ 4 → ∀ t ∈ shadow a b,
    view (f j) (6+j) t = -5*view (g j) (3+j) t

variable {U V : Keys} {a b : F}

theorem read_full (u : IntegralDual U) (w : Weights) (t : F)
    {j n : ℕ} (hn : U.card+j = n) (ht : n ≤ 11) :
    (bundle u w t).coeff j = view (pick u w j) n t := by
  rw [bundle_coeff u w t (show U.card+j ≤ 11 by omega)]
  unfold view
  symm
  apply Finset.sum_subset (Finset.range_mono ht)
  intro k _ hk
  have hnk : n ≤ k := Nat.le_of_not_gt (fun e => hk (Finset.mem_range.mpr e))
  rw [pick_far u w (hn.le.trans hnk),zero_mul]

theorem physical_sheets {q : C22ProjectiveRoot} {A B : Signal}
    (u : IntegralDual U) (v : IntegralDual V)
    (hu : U.card = 6) (hv : V.card = 3) (hg : Good a b)
    (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    ∃ f g : Weights, Sheets a b (pick u f) (pick v g) := by
  obtain ⟨f,g,h0,hc⟩ := scaled_rows u v hu hv hg h
  have hz (s : Shot a b) (j : ℕ) (hj : j ≤ 4) :
      view (pick u f j) (6+j) s.site +
      (-5*(s.side:F))*view (pick v g j) (3+j) s.site = 0 := by
    have h' := X_pow_dvd_iff.mp (hc s) j (show j < 10 by omega)
    rw [coeff_add,coeff_C_mul,read_full u f _ (show U.card+j = 6+j by rw [hu])
      (by omega),read_full v g _ (show V.card+j = 3+j by rw [hv]) (by omega)] at h'
    exact h'
  refine ⟨f,g,?_,?_,?_⟩
  · intro j hj
    rw [pick_low v g (by omega : j < 11) (by omega : 2 < V.card)]
    exact h0 j hj
  · intro j hj t ht
    have he := hz (.light t ht) j hj
    simp only [Shot.site,Shot.side,Int.cast_one,mul_one,neg_mul] at he
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)
  · intro j hj t ht
    have he := hz (.dark t ht) j hj
    simp only [Shot.site,Shot.side,Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_neg] at he
    exact sub_eq_zero.mp (by rw [neg_mul,sub_neg_eq_add]; exact he)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
