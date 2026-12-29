module

public import Cyc22CapPhysical
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- At each minority site remove the other minority row, keeping
the identical seven majority rows and the entire column set. -/
theorem centre_channels {q : C22ProjectiveRoot} {U V : Shore} {X Y : Keys}
    (hx : X.card = 7)
    (ho : (keys U 0 = X ∧ keys U 1 = Y) ∨ (keys U 1 = X ∧ keys U 0 = Y))
    (hk : (c22OrderedFourierMinor q U V).rank < 8) (y : F) (hy : y ∈ Y) :
    ∃ A B, ChannelsAt q X {y} (keys V 0) (keys V 1) A B := by
  have hs : ({y} : Keys) ⊆ Y := Finset.singleton_subset_iff.mpr hy
  rcases ho with ⟨h₀,h₁⟩|⟨h₁,h₀⟩
  · obtain ⟨W,hW,ha,hb⟩ := restrict_keys (U := U) (X := X) (Y := {y})
      (by rw [h₀]) (by rw [h₁]; exact hs)
    have hc : W.card = 8 := by rw [← key_total W,ha,hb,hx,Finset.card_singleton]
    have hr := (submask_rank q hW (Finset.Subset.refl V)).trans_lt hk
    rw [← hc] at hr
    have hw := physical_channels hr
    rw [ha,hb] at hw
    exact hw
  · obtain ⟨W,hW,ha,hb⟩ := restrict_keys (U := U) (X := {y}) (Y := X)
      (by rw [h₀]; exact hs) (by rw [h₁])
    have hc : W.card = 8 := by rw [← key_total W,ha,hb,hx,Finset.card_singleton]
    have hr := (submask_rank q hW (Finset.Subset.refl V)).trans_lt hk
    rw [← hc] at hr
    have hw := physical_channels hr
    rw [ha,hb] at hw
    obtain ⟨A,B,hAB⟩ := hw
    exact ⟨B,A,hAB.swap⟩

theorem two_centre_exclusion {q : C22ProjectiveRoot} {C D X Y : Keys} {h : F}
    (b : OneHole C D h) (hx : X.card = 7) (hy : Y.card = 2)
    (hc : ∀ y ∈ Y, ∃ A B, ChannelsAt q X {y} C D A B) : False := by
  have hg (y : F) (hY : y ∈ Y) (x : F) (hX : x ∈ Xᶜ) (r : F) (hR : r ∈ Xᶜ) :
      spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D) (y-x) =
      spectrum (c22ActualCRTPrimeRoot q) (recentre h C) (recentre h D) (y-r) := by
    obtain ⟨A,B,v⟩ := hc y hY
    have hn := mul_ne_zero (v.spike b hx) (capWave_ne q (h*y))
    apply mul_left_cancel₀ hn
    exact (v.hole_value b (Finset.mem_compl.mp hX)).trans
      (v.hole_value b (Finset.mem_compl.mp hR)).symm
  obtain ⟨y,hY,z,hZ,hyz⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have h₁ := two_centres (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    b.balanced (S := Xᶜ) hyz (hg y hY) (hg z hZ)
  rw [Finset.card_compl,ZMod.card] at h₁
  omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
