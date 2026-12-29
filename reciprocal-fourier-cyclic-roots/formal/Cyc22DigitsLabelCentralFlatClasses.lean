module

public import Cyc22DigitsLabelCentralFlatSlopes

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {s t x y z k : F}

theorem diagonal_fibre (hs : s ∈ diagonalSites y z) :
    fibre y z s = diagonalSites y z := by
  have he := diag_mem.mp hs
  ext x
  rw [fibre_mem,diag_mem]
  constructor
  · rintro (⟨hy,hz⟩|⟨hx,_⟩)
    · exact hy.trans (he.trans hz.symm)
    · exact hx
  · exact fun hx => .inr ⟨hx,he⟩

theorem skew_fibre (hk : k ≠ 0) (hs : s ∈ skewSites y z k) :
    fibre y z s = skewSites y z k := by
  obtain ⟨hz,hm,hd⟩ := skew_mem.mp hs
  ext x
  rw [fibre_mem]
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := h.resolve_right (fun e => hd e.2)
    apply skew_mem.mpr
    refine ⟨?_,mark_mem.mpr (ha.trans (mark_mem.mp hm)),?_⟩
    · intro he
      exact hz ((hit_zero s z).mp (hb.symm.trans ((hit_zero x z).mpr he.symm))).symm
    · exact fun hx => hd (ha.symm.trans (hx.trans hb))
  · intro hx
    exact .inl ⟨(mark_mem.mp (skew_mem.mp hx).2.1).trans (mark_mem.mp hm).symm,
      (second_mark hk hx).trans (second_mark hk hs).symm⟩

/-- A zero mark determines the physical key. Thus neither
endpoint can belong to a nontrivial off-diagonal fibre. -/
theorem nontrivial_class (hyz : y ≠ z) (hst : s ≠ t) (h : same y z t s) :
    s ∈ diagonalSites y z ∨ s ∈ largeFibre y z ∨ s ∈ smallFibre y z := by
  by_cases hd : diagonal y z s
  · exact .inl (diag_mem.mpr hd)
  obtain ⟨ha,hb⟩ := h.resolve_right (fun e => hd e.2)
  have h₁ : y ≠ s := fun he => hst (he.symm.trans
    ((hit_zero t y).mp (ha.trans ((hit_zero s y).mpr he))))
  have h₂ : z ≠ s := fun he => hst (he.symm.trans
    ((hit_zero t z).mp (hb.trans ((hit_zero s z).mpr he))))
  rcases mark_choice (sub_ne_zero.mpr hyz.symm) h₁ with hl|hs
  · exact .inr (.inl (skew_mem.mpr ⟨h₂.symm,hl,hd⟩))
  · rw [neg_sub] at hs
    exact .inr (.inr (skew_mem.mpr ⟨h₂.symm,hs,hd⟩))

/-- Same labels in both directions. A marked pair is eligible
precisely when contained in one of the three genuine fibres. -/
theorem class_iff (hyz : y ≠ z) (hst : s ≠ t) :
    same y z t s ↔
      (s ∈ diagonalSites y z ∧ t ∈ diagonalSites y z) ∨
      (s ∈ largeFibre y z ∧ t ∈ largeFibre y z) ∨
      (s ∈ smallFibre y z ∧ t ∈ smallFibre y z) := by
  have hl := sub_ne_zero.mpr hyz.symm
  have hs := sub_ne_zero.mpr hyz
  constructor
  · intro h
    have ht := fibre_mem.mpr h
    rcases nontrivial_class hyz hst h with hd|hL|hS
    · exact .inl ⟨hd,diagonal_fibre hd ▸ ht⟩
    · exact .inr (.inl ⟨hL,by rw [skew_fibre hl hL] at ht; exact ht⟩)
    · exact .inr (.inr ⟨hS,by rw [skew_fibre hs hS] at ht; exact ht⟩)
  · intro h
    apply fibre_mem.mp
    rcases h with ⟨hd,ht⟩|⟨hL,ht⟩|⟨hS,ht⟩
    · rw [diagonal_fibre hd]
      exact ht
    · rw [skew_fibre hl hL]
      exact ht
    · rw [skew_fibre hs hS]
      exact ht

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
