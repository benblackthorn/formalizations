module

public import Cyc22DigitsLabelCentralFlatQuadSevenRowSlope
public import Cyc22DigitsLabelCentralFlatQuadSevenScarce

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- Ordered pair of column key sets for the sixth-order tests. -/
structure Sheet where
  /-- First set in the ordered pair of sheet columns. -/
  d : Keys
  /-- Second set in the ordered pair of sheet columns. -/
  j : Keys

instance : DecidableEq Sheet := fun a b =>
  decidable_of_iff (a.d = b.d ∧ a.j = b.j) (by
    constructor
    · cases a
      cases b
      simp
    · rintro rfl
      exact ⟨rfl,rfl⟩)

/-- Simultaneous affine representation of the two given column sets. -/
abbrev Sheet.supports (g : Sheet) (D J : Keys) :=
  ∃ w d : F, d ≠ 0 ∧ changeKeys w d g.d = D ∧ changeKeys w d g.j = J

/-- Invariance of both sheet columns under negation. -/
abbrev Sheet.fixed (g : Sheet) :=
  changeKeys 0 (-1) g.d = g.d ∧ changeKeys 0 (-1) g.j = g.j

/-- Coverage of singular frame columns by the listed sheets in either order. -/
abbrev Columns (G : Finset Sheet) (q : C22ProjectiveRoot) :=
  ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J →
    ∃ g ∈ G, g.supports D J ∨ g.supports J D

/-- Candidate formed from two quartic root sets, a displacement and the sheet columns. -/
abbrev seatOf (g : Sheet) (L M : Triple) (δ : F) : Seat :=
  ⟨decide (δ = 1),curve L,changeKeys δ 1 (curve M),g.d,g.j⟩

/-- Pure scalar conditions, including both signs of each cubic.
No coordinate mask or frequency rank test in this predicate. -/
abbrev Permit (g : Sheet) (L M : Triple) (δ : F) :=
  Legal L ∧ Legal M ∧
    ((δ = 0 ∧ (L.q = 1 ∨ L.q = 2)) ∨ (δ = 1 ∧ Low.bracket g.d g.j id = 0)) ∧
    ∀ n : Fin 7, moment L M δ g.d g.j n.val = 0

/-- Inclusion of the candidates allowed by each sheet in the specified collection. -/
abbrev Purchases (G : Finset Sheet) (S : Finset Seat) :=
  ∀ g ∈ G, ∀ L M δ, Permit g L M δ →
    seatOf g L M δ ∈ S ∧ (δ = 1 → g.fixed)

theorem total_four (hy : Y.card = 4) :
    Low.total Y = 4 * average Y := by
  rw [Low.total,average,hy,show (↑(4:ℕ) : F) = 4 by decide,mul_comm,
    div_mul_cancel₀ _ (by decide : (4:F) ≠ 0)]

/-- No nonzero-shift profile can use a nonvanishing first weight. -/
theorem authorize {g : Sheet} (jet : Low.Jets q) (law : Law q)
    (f : Frame Y T g.d g.j) (h : Singular q Y T g.d g.j)
    (h0 : average Y = 0) (hm : ModeFits Y T a) :
    Permit g (dataAt Y) (dataAt T) (average T) := by
  refine ⟨(row_read f.y).1,(row_read f.t).1,?_,?_⟩
  · rcases hm with ⟨hz,hq,_⟩ | ⟨hz,_⟩
    · exact .inl ⟨hz,hq⟩
    have hh := jet.linear f h
    rw [total_four f.t,total_four f.y,h0,hz,mul_zero,mul_one,sub_zero] at hh
    exact .inr ⟨hz,(mul_eq_zero.mp hh).resolve_left (by decide)⟩
  intro n
  have hh := law f h n.val (by omega)
  rwa [h0,sub_zero] at hh

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
