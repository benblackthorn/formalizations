module

public import Cyc22SquareRemaining

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- No representatives, guessed ranks or changes of q. -/
abbrev NineTenCap (q : C22ProjectiveRoot) : Prop :=
  ∀ U V : Shore, U.card = 9 → V.card = 10 →
    majority U = 7 → bandMinority U = 2 →
    majority V = 5 → bandMinority V = 5 →
    doubles V = 0 → doubles U ≤ 2 →
    8 ≤ (c22OrderedFourierMinor q U V).rank

/-- Expected counts of positive sites in every remaining shape. -/
abbrev ElevenCounts (q : C22ProjectiveRoot) : Prop :=
  ∀ m n : ℕ, RemainingShape m n → (positiveSites q m n).card = chartCount m n

theorem cap_of_nine_ten {q : C22ProjectiveRoot} (hc : NineTenCap q)
    {m n : ℕ} (hs : SimpleShape m n) {p : Masks} (hp : p ∈ shape m n)
    (hf : Fits p) : loss q (sites p) ≤ 1 := by
  obtain ⟨U,V⟩ := p
  obtain ⟨hu,hv⟩ := mem_shape.mp hp
  change U.card = m at hu
  change V.card = n at hv
  have h : SimpleShape U.card V.card := by rw [hu,hv]; exact hs
  by_contra hn
  obtain ⟨hm,hn',ha,hb,hd,he,hr,hj⟩ :=
    cap_exception (q := q) (U := U) (V := V) h hf (lt_of_not_ge hn)
  have hk := hc U V hm hn' ha hb hd he hr hj
  rw [loss_sites] at hn
  dsimp only at hn
  omega

theorem simple_reduced {q : C22ProjectiveRoot} (hc : NineTenCap q)
    (hn : ElevenCounts q) : SimpleCounts q where
  cap := fun _ _ hs _ hp hf => cap_of_nine_ten hc hs hp hf
  count := by
    intro m n hs
    by_cases h : RemainingShape m n
    · exact hn m n h
    · exact simple_empty_count q hs h

theorem euler_reduced {q : C22ProjectiveRoot} (g : CentralMirror q)
    (c : NineTenCap q) (h : ElevenCounts q) (f : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) :=
  euler_of_five g (simple_reduced c h) f

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
