module

public import BHP9HexCounts

import BHP9HexRoot

public section

noncomputable section
namespace BHP9.Hexagon

variable {I : Type} {z : ℂ}

/- No reindexing of the six original observations. -/
/-- All values have a common nonzero factor times one of the four phases `±1, ±z`. -/
@[expose] def Near (z : ℂ) (r : I → ℂ) : Prop :=
  ∃ u : ℂ, u ≠ 0 ∧ ∃ s : I → ℤ, (∀ i, Sign (s i)) ∧
    ∀ i, r i = u*(s i:ℂ) ∨ r i = u*((s i:ℂ)*z)

private theorem wrap (hz : IsPrimitiveRoot z 12) (k : Fin 6) :
    ∃ e : ℤ, Sign e ∧ z^(k+1).val = (e:ℂ)*z^k.val*z := by
  by_cases h : k = 5
  · subst k
    refine ⟨-1,Or.inr rfl,?_⟩
    change z^0 = ((-1:ℤ):ℂ)*z^5*z
    push_cast
    linear_combination (antipode hz)
  · refine ⟨1,Or.inl rfl,?_⟩
    have e : (k+1).val = k.val+1 := by
      fin_cases k <;> first | rfl | exact (h rfl).elim
    rw [e,pow_succ,Int.cast_one,one_mul]

private theorem side (hz : IsPrimitiveRoot z 12)
    (r : I → ℂ) (d : I → Fin 6) (s : I → ℤ) (hs : ∀ j, Sign (s j))
    (read : ∀ j, r j = (s j:ℂ)*z^(d j).val)
    (k : Fin 6) (hk : ∀ j, d j = k ∨ d j = k+1) : Near z r := by
  obtain ⟨e,us,hw⟩ := wrap hz k
  let s' (j : I) : ℤ := if d j = k then s j else s j*e
  refine ⟨z^k.val,pow_ne_zero _ (hz.ne_zero (by decide)),s',?_,?_⟩
  · intro j
    by_cases h : d j = k
    · simpa [s',h] using hs j
    rcases hs j with r₁|r₁ <;> rcases us with r₂|r₂ <;> simp [s',h,r₁,r₂,Sign]
  · intro j
    by_cases h : d j = k
    · left
      simp only [s',h,ite_true,read]
      ring
    · right
      have hh := (hk j).resolve_left h
      rw [read,show s' j = s j*e by simp [s',h],hh,hw,Int.cast_mul]
      ring

variable [Fintype I]

theorem row (hz : IsPrimitiveRoot z 12) (six : Fintype.card I = 6)
    (r : I → ℂ) (roots : ∀ i, r i ^ 12 = 1) :
    Complex.normSq (∑ j, (r j)^2) ≤ 36 ∧
    ((∑ j, r j) = 0 → 16 < Complex.normSq (∑ j, (r j)^2) → Near z r) := by
  choose d s hs using fun j => digit hz (r j) (roots j)
  have sig (j : I) : Sign (s j) := (hs j).1
  have read (j : I) : r j = (s j:ℂ)*z^(d j).val := (hs j).2
  have chk := bins d s sig
  have h (k : Fin 6) := (chk k).nonneg
  have size := total six d
  rw [read_score hz r d s sig read]
  constructor
  · have h' := upper (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)
    rw [size,show (6:ℤ)^2 = 36 by decide] at h'
    exact_mod_cast h'
  · intro zero high
    have g : poly6 (bin d s) z = 0 := by
      rw [grouped]
      simpa only [read] using zero
    obtain ⟨k,hk⟩ := neighbours (pop d) (bin d s) chk (parity hz _ g) size
      (by exact_mod_cast high)
    exact side hz r d s sig read k fun j => hk (d j) (occupied d j)

end BHP9.Hexagon
