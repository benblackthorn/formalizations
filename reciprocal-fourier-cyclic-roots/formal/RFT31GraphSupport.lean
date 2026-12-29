module

public import RFT31GraphLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

variable {K : Subfield ℂ} {w u : ZMod n → ℂ}

theorem sparse_energy_mem (hw : ∀ k, w k ∈ K)
    (he : ∀ k, transform ω u k ≠ 0 → energy ω u k = w k) (k : ZMod n) :
    energy ω u k ∈ K := by
  by_cases h : transform ω u k = 0
  · rw [energy, h, zero_mul]
    exact K.zero_mem
  · rw [he k h]
    exact hw k

theorem edge_support (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hw : ∀ k, w k ∈ K)
    (hu : ∀ j, u j = 0 ∨ IsOfFinOrder (u j))
    (he : ∀ k, transform ω u k ≠ 0 → energy ω u k = w k)
    {k l : ZMod n} (h : edge K w k l) :
    transform ω u k ≠ 0 ↔ transform ω u l ≠ 0 := by
  obtain ⟨_, q, a, m, hq, _, hn, _, hkl, P, hp, hP, s, t, hs, ht, hm, hne⟩ := h
  obtain ⟨U, V, hU, hV, hred⟩ :=
    sparse_lift hω hk hu (sparse_energy_mem hw he) P hp hq hn hP hkl
  constructor
  · intro h1 h2
    refine same_nonzero P hne hred ?_ ?_
    · exact Subtype.ext (hU.trans ((he k h1).trans hs.symm))
    · apply Subtype.ext
      change (V : ℂ) = 0
      rw [hV, energy, h2, zero_mul]
  · intro h1 h2
    have hne' : Ideal.Quotient.mk P t ≠ 0 := by rw [← hm]; exact hne
    refine same_nonzero P hne' hred.symm ?_ ?_
    · exact Subtype.ext (hV.trans ((he l h1).trans ht.symm))
    · apply Subtype.ext
      change (U : ℂ) = 0
      rw [hU, energy, h2, zero_mul]

theorem connected_support (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hw : ∀ k, w k ∈ K) (hc : connected K w)
    (hu : ∀ j, u j = 0 ∨ IsOfFinOrder (u j))
    (he : ∀ k, transform ω u k ≠ 0 → energy ω u k = w k)
    (k l : ZMod n) : transform ω u k ≠ 0 ↔ transform ω u l ≠ 0 := by
  have h := hc k l
  induction h with
  | rel _ _ hkl => exact edge_support hω hk hw hu he hkl
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
