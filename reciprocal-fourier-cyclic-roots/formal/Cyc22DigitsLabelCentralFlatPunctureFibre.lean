module

public import Cyc22DigitsLabelCentralFlatLedger

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {s t k : F}

theorem puncture_level (hs : Ordinary s) :
    t ∈ fibreAt punctured s ↔ matched s t := by
  rw [at_mem]
  constructor
  · intro he
    by_cases h : s = t
    · subst t
      exact ⟨rfl,rfl⟩
    have ht := ordinary_marks punctured_band.vn (Ne.symm h) he.symm
    exact (punctured_eq hs ht).mp he
  · intro hm
    have ht : Ordinary t :=
      ⟨fun e => hs.1 ((hit_zero s 0).mp (hm.1.trans ((hit_zero t 0).mpr e.symm))).symm,
       fun e => hs.2 ((hit_zero s 1).mp (hm.2.trans ((hit_zero t 1).mpr e.symm))).symm⟩
    exact (punctured_eq hs ht).mpr hm

/-- Diagonal sites for zero and one with a fixed mark at zero. -/
abbrev diagonalHalf (k : F) := diagonalSites 0 1 ∩ markSites 0 k

theorem half_ordinary (hs : s ∈ diagonalHalf k) : Ordinary s := by
  obtain ⟨h₀,h₁⟩ := diag_avoids zero_ne_one (diag_mem.mp (Finset.mem_inter.mp hs).1)
  exact ⟨h₀.symm,h₁.symm⟩

theorem half_level (hs : s ∈ diagonalHalf k) :
    fibreAt punctured s = diagonalHalf k := by
  obtain ⟨hd,hm⟩ := Finset.mem_inter.mp hs
  have h₀ := diag_mem.mp hd
  have h₁ := mark_mem.mp hm
  ext t
  rw [puncture_level (half_ordinary hs),diagonalHalf,Finset.mem_inter,diag_mem,mark_mem]
  exact ⟨fun h => ⟨h.1.symm.trans (h₀.trans h.2),h.1.symm.trans h₁⟩,fun h =>
    ⟨h₁.trans h.2.symm,h₀.symm.trans (h₁.trans (h.2.symm.trans h.1))⟩⟩

theorem skew_ordinary (hk : k ≠ 0) (hs : s ∈ skewSites 0 1 k) : Ordinary s := by
  obtain ⟨h₁,hm,_⟩ := skew_mem.mp hs
  exact ⟨fun e => C22Digits.Center.sign_ne hk
    ((mark_mem.mp hm).symm.trans ((hit_zero s 0).mpr e.symm)),h₁⟩

theorem skew_level (hk : k ≠ 0) (hs : s ∈ skewSites 0 1 k) :
    fibreAt punctured s = skewSites 0 1 k := by
  have hd := (skew_mem.mp hs).2.2
  refine Eq.trans ?_ (skew_fibre hk hs)
  ext t
  rw [puncture_level (skew_ordinary hk hs),fibre_mem]
  exact ⟨fun h => .inl ⟨h.1.symm,h.2.symm⟩,fun h =>
    let e := h.resolve_right (fun u => hd u.2)
    ⟨e.1.symm,e.2.symm⟩⟩

/-- The diagonal is split by the first ordered mark. A
coarser equality that only remembered diagonal status would
merge two different two-sets and change the count. -/
theorem puncture_cover (h : Collision punctured s t) :
    s ∈ diagonalHalf 1 ∨ s ∈ diagonalHalf (-1) ∨
      s ∈ largeFibre 0 1 ∨ s ∈ smallFibre 0 1 := by
  have e := (punctured_eq h.ordinary h.swap.ordinary).mp h.equal
  rcases nontrivial_class zero_ne_one h.apart (.inl ⟨e.1.symm,e.2.symm⟩) with hd|hs
  · rcases mark_choice one_ne_zero h.ordinary.1.symm with hm|hm
    · exact .inl (Finset.mem_inter.mpr ⟨hd,hm⟩)
    · exact .inr (.inl (Finset.mem_inter.mpr ⟨hd,hm⟩))
  · exact .inr (.inr hs)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
