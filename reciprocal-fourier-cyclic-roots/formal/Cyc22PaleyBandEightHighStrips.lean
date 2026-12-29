module

public import Cyc22PaleyBandEightEqualZero
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
public import Cyc22PaleyBandEightRectangle
public import Cyc22PaleyBandSevenSingleDecode

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

/-- Positive eight-by-eight masks of row majority seven and column majority six. -/
@[expose] def sector (q : C22ProjectiveRoot) : Finset Masks :=
  (positiveSites q 8 8).filter fun T => majority T.1 = 7 ∧ majority T.2 = 6

variable {q : C22ProjectiveRoot} {U V : Shore} {X M N : Keys} {A B : Signal} {y : F}

/-- The collision on U follows from a determinant obstruction, not
from reducing a chosen complex null vector. -/
theorem profile (hp : (U,V) ∈ sector q) :
    U.card = 8 ∧ V.card = 8 ∧ doubles U = 1 ∧ doubles V = 0 ∧
    (c22OrderedFourierMinor q U V).rank < U.card := by
  obtain ⟨h,hm,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨hu,hv⟩,hf,hl⟩ := membership.mp h
  change U.card = 8 at hu
  change V.card = 8 at hv
  change majority U = 7 at hm
  obtain ⟨_,ha,_⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  obtain ⟨hs,_,hd⟩ := split_numbers U
  rw [loss_sites] at hl
  dsimp only at hl
  have hv₀ : doubles V = 0 := by omega
  have hu₁ : doubles U ≠ 0 := by
    intro hu₀
    have hr := EqualLow.zero_full_rank q hu hv hu₀ hv₀
    omega
  exact ⟨hu,hv,by omega,hv₀,by omega⟩

/-- The complement is the three untouched keys. The two selected
minority columns have one common coefficient after dephasing. -/
theorem from_channels (v : ChannelsAt q X {y} M N A B) (hy : y ∈ X)
    (hc : X.card = 7) (hs : (M ∪ N).card = 8) (hd : Disjoint M N) :
    Circuit q (reflectKeys y (Xᶜ)) ((M ∪ N)ᶜ) N := by
  have hb : B y ≠ 0 := one_minor_ne v (by rw [hc,Finset.card_singleton,hs]; decide)
  refine ⟨dephase q A B y,2*B y,mul_ne_zero two_ne_zero hb,?_⟩
  intro k hk
  let L (t : F) := dephase q A B y t * capWave q (t*k)
  have h₁ : (∑ t ∈ M, L t) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    dsimp only [L,dephase]
    rw [v.plus t ht,zero_mul,zero_mul]
  have h₂ : (∑ t ∈ N, L t) = 2*B y*(∑ t ∈ N, capWave q (t*k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only [L]
    rw [strip_value v ht]
  have he : (∑ t : F, L t) = 0 := strip_zero v hy hk
  rw [← Finset.sum_add_sum_compl (M ∪ N) L,Finset.sum_union hd,h₁,zero_add,h₂,
    add_comm] at he
  exact he

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
