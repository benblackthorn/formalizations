module

public import Cyc22DigitsLabelCentralFlatQuadArrayExact
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

variable {X Y : Array11} {u v : F} {E : Keys}

/-- Integer array on residues read from the literal eleven-by-eleven table. -/
abbrev literalWords (v : Fin 11 → Fin 11 → ℤ) : Array11 :=
  fun x y => v ⟨x.val,ZMod.val_lt x⟩ ⟨y.val,ZMod.val_lt y⟩

/-- Vanishing of every digit in a coefficient row. -/
abbrev blankDigits (v : CoeffRow) : Prop := ∀ j, v j = 0

theorem digits_iff (v : CoeffRow) : blankDigits v ↔ v = 0 := by
  constructor
  · exact fun h => funext h
  · rintro rfl
    exact fun _ => rfl

/-- Equivalence of zero frequency sum and bright-set membership. -/
abbrev posCheck (X Y : Array11) (v : F) (N : Keys) (s : F) :=
  blankDigits (frequency X s + frequency Y s) ↔ s ∈ bright v N

/-- Equivalence of zero frequency difference and membership in the enlarged dark set. -/
abbrev negCheck (X Y : Array11) (u : F) (N E : Keys) (s : F) :=
  blankDigits (frequency X s - frequency Y s) ↔ s ∈ dark u N ∪ E

theorem witnessed (ax : zeroMass X) (ay : zeroMass Y)
    (sx : ∀ s, blankDigits (X s) ↔ s ∈ positions t)
    (sy : ∀ s, blankDigits (Y s) ↔ s ∉ positions y)
    (px : ∀ s, posCheck X Y v N s) (py : ∀ s, negCheck X Y u N E s) :
    Witness X Y y t u v N E :=
  ⟨ax,ay,fun s => (digits_iff _).symm.trans (sx s),fun s => (digits_iff _).symm.trans (sy s),
    fun s => (digits_iff _).symm.trans (px s),fun s => (digits_iff _).symm.trans (py s)⟩

theorem every_key (P : F → Prop) (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3)
    (h₄ : P 4) (h₅ : P 5) (h₆ : P 6) (h₇ : P 7) (h₈ : P 8) (h₉ : P 9)
    (h₁₀ : P 10) : ∀ s, P s := by
  intro s
  have hl := ZMod.val_lt s
  rw [← ZMod.natCast_zmod_val s]
  generalize s.val = m at hl ⊢
  interval_cases m
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈
  · exact h₉
  exact h₁₀

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
