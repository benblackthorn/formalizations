module

public import Cyc22DigitsLabelCentralFlatJetDuoTie

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {X Y X' Y' C D : Keys} {x : F}
  {q : C22ProjectiveRoot} {A B : Signal}

theorem first_mono (hx : X ⊆ X') (hy : Y ⊆ Y') :
    evenFirst X Y ⊆ evenFirst X' Y' := by
  intro i hi
  by_cases h : c22ActualSiteParity i = 0
  · simp only [evenFirst,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_left h] at hi ⊢
    exact hx hi
  simp only [evenFirst,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right h] at hi ⊢
  exact hy hi

theorem place_mono (b : Bool) (hx : X ⊆ X') (hy : Y ⊆ Y') :
    place b X Y ⊆ place b X' Y' := by
  cases b
  · exact first_mono hy hx
  exact first_mono hx hy

theorem within_erase (ha : Within X A) (hz : A x = 0) : Within (X.erase x) A :=
  fun r hr => Finset.mem_erase.mpr ⟨fun e => hr (e.symm ▸ hz),ha r hr⟩

/-- Solder on the smaller row mask. Both larger row masks
receive the same nonzero function Fin 22 → ℂ. -/
theorem exchange_row (b c : Bool) (w : ChannelsAt q X Y C D A B)
    (hz : A x = 0) (z : F) :
    ∃ r, WordOn q (place b X Y) (place c C D) r ∧
      WordOn q (place b (X.erase x) (insert z Y)) (place c C D) r := by
  have hw : ChannelsAt q (X.erase x) Y C D A B :=
    ⟨within_erase w.left hz,w.right,w.plus,w.minus,w.nontrivial⟩
  obtain ⟨r,hr,_⟩ := trace_channels (place_sides b _ _) (place_sides c _ _) hw
  have hi : X.erase x ⊆ X := fun _ he => (Finset.mem_erase.mp he).2
  have hj : Y ⊆ insert z Y := fun _ he => Finset.mem_insert.mpr (.inr he)
  have h₀ := place_mono b hi (Finset.Subset.refl Y)
  have h₁ := place_mono b (Finset.Subset.refl (X.erase x)) hj
  exact ⟨r,⟨hr.active,fun i he => h₀ (hr.row i he),hr.column⟩,
    ⟨hr.active,fun i he => h₁ (hr.row i he),hr.column⟩⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
