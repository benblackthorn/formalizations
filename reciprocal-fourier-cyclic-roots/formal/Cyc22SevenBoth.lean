module

public import Cyc22SevenTenth

/-!
# Both original signed survivors restore a specific tenth column
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem orient_unit (E : Finset F) (b : ℕ) (η : ℂ)
    (hc : η * (-1 : ℂ)^b = colourSign E 0) : η = 1 ∨ η = -1 := by
  let p := (-1 : ℂ)^b
  have hp : p*p = 1 := by
    unfold p
    rw [← mul_pow]
    simp
  have he : colourSign E 0 * colourSign E 0 = 1 := by
    by_cases h : (0 : F) ∈ E <;> simp [colourSign, h]
  have hz : (η - 1)*(η - -1) = 0 := by
    calc
      _ = η*η - 1 := by ring
      _ = η*η*(p*p) - 1 := by rw [hp, mul_one]
      _ = (η*p)*(η*p) - 1 := by ring
      _ = 0 := by
        change η*p = colourSign E 0 at hc
        rw [hc, he, sub_self]
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem neg_sites (r : F) (hp : r ≠ 1) (hm : r ≠ -1) :
    -r ≠ 1 ∧ -r ≠ -1 := by
  constructor
  · intro h
    exact hm (by rw [← h, neg_neg])
  · intro h
    exact hp (neg_injective h)

/-- Reflect both the parameter and labels. The missing site on the original minus
child is z+d, not z−d. -/
theorem minus_parent (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (A : F → ℂ) (B η : ℂ) (hη : η = 1 ∨ η = -1)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (hc : ∀ r : F, r ≠ 1 → r ≠ -1 →
      η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign minus r)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0) :
    Restores q M row j A B η col (z+d) ∧
    (B ≠ 0 → RowPattern M (c22ActualSiteResidue j) A) := by
  let v := fun r : F => col (-r)
  have hre (r : F) (hp : r ≠ 1) (hm : r ≠ -1) : c22ActualSiteResidue (v r) = z+(-d)*r := by
    obtain ⟨hp',hm'⟩ := neg_sites r hp hm
    change c22ActualSiteResidue (col (-r)) = _
    rw [hcol _ hp' hm']
    ring
  have he (r : F) (hp : r ≠ 1) (hm : r ≠ -1) :
      η * (-1 : ℂ) ^ (c22ActualSiteParity (v r)).val = colourSign plus r := by
    obtain ⟨hp',hm'⟩ := neg_sites r hp hm
    exact (hc _ hp' hm').trans (reflect_colour r)
  have hz (r : F) (hp : r ≠ 1) (hm : r ≠ -1) : entrySum q M row j A B (v r) = 0 := by
    obtain ⟨hp',hm'⟩ := neg_sites r hp hm
    exact hdep _ hp' hm'
  obtain ⟨⟨c, hk, hs, hnew, hsum⟩, hpat⟩ :=
    plus_parent q M hM row j α hopp hrow A B η hη v z (-d) (neg_ne_zero.mpr hd) hre he hz
  refine ⟨⟨c, by simpa only [sub_neg_eq_add] using hk, hs, ?_, hsum⟩, hpat⟩
  intro r hp hm
  obtain ⟨hp', hm'⟩ := neg_sites r hp hm
  simpa only [v, neg_neg] using hnew (-r) hp' hm'

/-- Both four-site survivors, with an actual nonzero row dependence on the selected
labels. No nonzero singleton or support-class hypothesis is required. -/
theorem signed_parent_column (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (A : F → ℂ) (B η : ℂ) (hnt : B ≠ 0 ∨ ∃ x ∈ M, A x ≠ 0)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (E : Finset F) (hE : E = plus ∨ E = minus)
    (hc : ∀ r : F, r ≠ 1 → r ≠ -1 →
      η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign E r)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0) :
    B ≠ 0 ∧ RowPattern M (c22ActualSiteResidue j) A ∧
      ((E = plus ∧ Restores q M row j A B η col (z-d)) ∨
       (E = minus ∧ Restores q M row j A B η col (z+d))) := by
  have hη := orient_unit E _ η (hc 0 zero_ne_one (by decide))
  have hb : B ≠ 0 := by
    intro hz
    have hu := original_majority_zero q M hM row α hrow col z d hd hcol A
      (fun r hp hm => by simpa only [entrySum, hz, zero_mul, add_zero] using hdep r hp hm)
    rcases hnt with h | ⟨x, hx, hn⟩
    · exact h hz
    · exact hn (hu x hx)
  rcases hE with rfl | rfl
  · obtain ⟨hs, ha⟩ := plus_parent q M hM row j α hopp hrow A B η hη col z d hd hcol hc hdep
    exact ⟨hb, ha hb, .inl ⟨rfl, hs⟩⟩
  · obtain ⟨hs, ha⟩ := minus_parent q M hM row j α hopp hrow A B η hη col z d hd hcol hc hdep
    exact ⟨hb, ha hb, .inr ⟨rfl, hs⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
