module

public import Cyc22PaleyAdjacentInput

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

variable {U V W : Shore} {q : C22ProjectiveRoot} {A B : Signal}

/-- A nonzero supported solution, with the actual even and odd columns. -/
abbrev On (q : C22ProjectiveRoot) (U V : Shore) (A B : Signal) :=
  ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B

/-- No spare zero on either column layer. A shared residue contributes
two constraints, and a zero of the other sign at a singleton is spare. -/
abbrev Sharp (q : C22ProjectiveRoot) (V : Shore) (A B : Signal) :=
  (∀ t : F, ft q (A+B) t = 0 ↔ t ∈ keys V 0) ∧
    (∀ t : F, ft q (A-B) t = 0 ↔ t ∈ keys V 1)

theorem lower (h : V ⊆ W) (s : Fin 2) : keys V s ⊆ keys W s := by
  intro t ht
  exact mem_keys.mpr (h (mem_keys.mp ht))

theorem recover (h : keys V 0 ⊆ keys W 0) (k : keys V 1 ⊆ keys W 1) : V ⊆ W := by
  have meet (s : Fin 2) (e : keys V s ⊆ keys W s) : keys (V ∩ W) s = keys V s := by
    ext t
    rw [mem_keys,Finset.mem_inter,mem_keys]
    exact ⟨And.left,fun ht => ⟨ht,mem_keys.mp (e (mem_keys.mpr ht))⟩⟩
  have hc : (V ∩ W).card = V.card := by
    rw [← key_total,meet 0 h,meet 1 k,key_total]
  exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc.ge)

theorem restrict (h : V ⊆ W) (e : On q U W A B) : On q U V A B :=
  ⟨e.left,e.right,fun t ht => e.plus t (lower h 0 ht),
    fun t ht => e.minus t (lower h 1 ht),e.nontrivial⟩

theorem sizes (p : (U,V) ∈ positiveSites q 8 9) : U.card = 8 ∧ V.card = 9 :=
  mem_shape.mp (Finset.mem_filter.mp p).1

theorem witness (p : (U,V) ∈ positiveSites q 8 9) :
    ∃ A B, On q U V A B :=
  physical_channels (q := q) (U := U) (V := V) (by rw [nine_rank p,(sizes p).1]; decide)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
