module

public import Cyc22DigitsLabelCentralAttachment
import Mathlib.Data.Fintype.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D : Keys}

/-- Every two distinct positions in the second layer admit channel data. -/
abbrev ReadPairs (q : C22ProjectiveRoot) (X Y C D : Keys) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → PairChannels q X C D y z

theorem impossible (hx : X.card = 8) (hy : Y.card = 3)
    (hpp : Pattern C D) (w : ReadPairs q X Y C D) : False := by
  have hm : (Xᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,hx]
  rcases hpp with ⟨hf,_,h,a,p,hh,_⟩|⟨u,v,hu,hv,a,hp⟩
  · have ht : 8 ≤ (C ∪ D).card := by rw [hf,Finset.card_univ,ZMod.card]; decide
    apply full_grid (q := q) hm hy p.unit
    intro y hY z hz hyz
    obtain ⟨A,B,r⟩ := w y hY z hz hyz
    exact attach_full (coefficients r h hx ht hyz) p hf hh
  · have ht : 8 ≤ (C ∪ D).card := by
      have h : ((C ∪ D)ᶜ).card = Fintype.card F - (C ∪ D).card := by
        rw [Finset.card_compl]
      rw [hv,Finset.card_singleton,ZMod.card] at h
      omega
    have he : u ≠ v := by
      intro e
      have h₁ : u ∈ C ∩ D := by rw [hu]; exact Finset.mem_singleton_self _
      have h₂ : v ∈ (C ∪ D)ᶜ := by rw [hv]; exact Finset.mem_singleton_self _
      exact Finset.mem_compl.mp h₂ (e ▸ Finset.mem_union_left D (Finset.mem_inter.mp h₁).1)
    rcases hp with p|p
    · apply hole_grid_double (q := q) hm hy (sub_ne_zero.mpr he)
      intro y hY z hz hyz
      obtain ⟨A,B,r⟩ := w y hY z hz hyz
      have hw := attach_hole (coefficients r u hx ht hyz) p hu hv (.inl rfl)
      rw [sub_self] at hw
      exact hw
    · apply hole_grid_hole (q := q) hm hy (sub_ne_zero.mpr he)
      intro y hY z hz hyz
      obtain ⟨A,B,r⟩ := w y hY z hz hyz
      have hw := attach_hole (coefficients r v hx ht hyz) p hu hv (.inr rfl)
      rw [sub_self] at hw
      exact hw

theorem sorted_ten {U V : Shore} (hu : U.card = 11) (hv : V.card = 11)
    (hf : Fits (U,V)) (ho : bandMinority U ≤ bandMinority V) :
    10 ≤ (c22OrderedFourierMinor q U V).rank := by
  by_contra hn
  have hk : (c22OrderedFourierMinor q U V).rank ≤ 9 := by omega
  obtain ⟨X,Y,C,D,hu',hv',hx,hy,_,p⟩ := signed_pattern hu hv hf ho hk
  exact impossible hx hy p (q := q)
    (fun _ hY _ hz hyz => pair_channels hx hu' hv' hk hY hz hyz)

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
