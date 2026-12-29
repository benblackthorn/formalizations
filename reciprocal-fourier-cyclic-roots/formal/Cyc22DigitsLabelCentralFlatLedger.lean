module

public import Cyc22DigitsLabelCentralFlatSymmetricJoin
public import Cyc22DigitsLabelCentralFlatZero
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Classical in
/-- Price for an unordered pair of actual normalized omission
sites. The tariff f may already include a joint supplement. -/
abbrev Follows (g : Keys → ℤ) (C : Keys) (f : ℕ × ℕ → ℤ) :=
  ∀ s t : F, s ≠ t → g {s,t} = if Collision C s t then f (readAt C s) else 0

variable {g : Keys → ℤ} {C : Keys} {f : ℕ × ℕ → ℤ} {s t : F}

theorem Follows.on_edge (h : Follows g C f) (e : Collision C s t) :
    g {s,t} = f (readAt C s) := (h s t e.apart).trans (ite_eq_left e)

theorem Follows.off_edge (h : Follows g C f) (hst : s ≠ t) (e : ¬Collision C s t) :
    g {s,t} = 0 := (h s t hst).trans (ite_eq_right e)

theorem Follows.stem_sum (h : Follows g C f) (q : C22ProjectiveRoot)
    (hc : GenericChart C) : ∑ T ∈ keyPairs, g T = f (0,0) := by
  obtain ⟨s,t,he,hu⟩ := generic_exact q hc
  have hm : ({s,t} : Keys) ∈ keyPairs := pairs_mem.mpr (Finset.card_pair he.apart)
  rw [Finset.sum_eq_single_of_mem _ hm]
  · rw [h.on_edge he,hc.regular s t he]
  · intro T hT hn
    obtain ⟨x,z,hxz,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp hT)
    exact h.off_edge hxz (fun e => hn (hu x z e))

theorem Follows.symmetric_sum (h : Follows g symmetricFour f) (q : C22ProjectiveRoot) :
    ∑ T ∈ keyPairs, g T = f (0,0) + f (0,0) := by
  let L : Finset Keys := {{3,4},{8,9}}
  have h₀ := first_symmetric
  have h₁ := second_symmetric q
  have hsub : L ⊆ keyPairs := by
    rw [show L = insert {3,4} ({{8,9}} : Finset Keys) from rfl,Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    exact ⟨pairs_mem.mpr (Finset.card_pair h₀.apart),pairs_mem.mpr (Finset.card_pair h₁.apart)⟩
  have hz : ∀ T ∈ keyPairs, T ∉ L → g T = 0 := by
    intro T hT hn
    obtain ⟨x,z,hxz,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp hT)
    apply h.off_edge hxz
    intro e
    apply hn
    rw [show L = insert {3,4} ({{8,9}} : Finset Keys) from rfl,Finset.mem_insert,
      Finset.mem_singleton]
    exact (symmetric_upper e).imp edge_sets edge_sets
  rw [← Finset.sum_subset hsub hz]
  unfold L
  rw [Finset.sum_insert (by decide),Finset.sum_singleton,h.on_edge h₀,h.on_edge h₁,
    symmetric_regular _ _ h₀,symmetric_regular _ _ h₁]

theorem reflected_level (hs : diagonal 0 1 s) :
    fibreAt reflectedPuncture s = diagonalSites 0 1 := by
  ext i
  rw [at_mem,diag_mem]
  by_cases he : s = i
  · subst i
    exact iff_of_true rfl hs
  rw [reflected_eq he,and_iff_right hs]

theorem reflected_bin (hs : diagonal 0 1 s) : readAt reflectedPuncture s = (2,1) := by
  classical
  rw [readAt,reflected_level hs,diagonal_size zero_ne_one,
    ite_eq_left (Or.inr (reflected_threshold hs))]

theorem Follows.reflected_sum (h : Follows g reflectedPuncture f) :
    ∑ T ∈ keyPairs, g T = 6 * f (2,1) := by
  have he : ∀ T ∈ keyPairs, g T =
      if T ∈ pairsOf (diagonalSites 0 1) then f (2,1) else 0 := by
    intro T hT
    obtain ⟨x,z,hxz,rfl⟩ := Finset.card_eq_two.mp (pairs_mem.mp hT)
    simp only [in_pair hxz,diag_mem]
    by_cases hd : diagonal 0 1 x ∧ diagonal 0 1 z
    · have hc : Collision reflectedPuncture x z :=
        ⟨reflected_band,hxz,(reflected_eq hxz).mpr hd⟩
      rw [ite_eq_left hd,h.on_edge hc,reflected_bin hd.1]
    · rw [ite_eq_right hd]
      exact h.off_edge hxz (fun hc => hd ((reflected_eq hxz).mp hc.equal))
  rw [Finset.sum_congr rfl he,pair_sum,diagonal_size zero_ne_one]
  norm_num [show Nat.choose 4 2 = 6 by decide]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
