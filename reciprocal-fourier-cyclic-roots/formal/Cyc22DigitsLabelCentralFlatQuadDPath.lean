module

public import Cyc22DigitsLabelCentralFlatQuadFourth
import Mathlib.Data.Finset.BooleanAlgebra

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

open C22Digits.Center (sides)

/-- Mask grid pairing two shifted quartets with a pinned column. -/
abbrev Dgrid (b c : Bool) (h k r a : F) (i : Fin 4) (j : Fin (nCard i)) : Masks :=
  (pairedRow b (positions (shift4 r a (pocket i j)))
    (positions (shift4 r a (cloud i))),pinC c h k)

theorem decode_four (hu : U.card = 11) (hb : bandMinority U = 4) :
    ∃ b T Y, T.card = 4 ∧ Y.card = 4 ∧ pairedRow b T Y = U := by
  obtain ⟨X,Y,hX,hx,hy⟩ := sides U
  obtain ⟨b,he⟩ := place_exact hX
  have hm := (split_numbers U).1
  exact ⟨b,Xᶜ,Y,by rw [Finset.card_compl,ZMod.card]; omega,by omega,
    by rw [pairedRow,compl_compl,he]⟩

theorem Dgrid_iff (hn : h ≠ k) :
    (U,pinC c h k) ∈ sectorMasks q 6 ↔ ∃ (b : Bool) (i : Fin 4)
      (r a : F) (j : Fin (nCard i)), a ∈ slopes (shapeIndex i) ∧
        Dgrid b c h k r a i j = (U,pinC c h k) := by
  constructor
  · intro hm
    obtain ⟨hu,hb,_⟩ := six_gate.mp hm
    obtain ⟨b,T,Y,ht,hy,rfl⟩ := decode_four hu hb
    obtain ⟨i,r,a,ha,he⟩ := cloud_exists hy
    have hh := other_sector hm
    change ((pairedRow b T Y)ᶜ,(pinC c h k)ᶜ) ∈ sectorMasks q 6 at hh
    rw [paired_swap,pinC_flip,← he] at hh
    obtain ⟨j,hj⟩ := void_cover i (slope_unit ha) hn ht hh
    exact ⟨b,i,r,a,j,ha,by rw [Dgrid,he,hj]⟩
  rintro ⟨b,i,r,a,j,ha,he⟩
  rw [← he]
  exact (card_double q b c hn r (slope_unit ha) i j).1

theorem Dgrid_other (b c : Bool) (h k r a : F) (i : Fin 4) (j : Fin (nCard i)) :
    other (Dgrid b c h k r a i j) =
      (pairedRow (!b) (positions (shift4 r a (cloud i)))
        (positions (shift4 r a (pocket i j))),pinR (!c) h k) := by
  simp only [other,paired_swap,pinC_flip]

theorem double_off (hn : h ≠ k) (ha : a ≠ 0) (i : Fin 4) (j : Fin (nCard i)) :
    ¬ Live q (Dgrid b c h k r a i j) := by
  intro he
  have hv := (card_double q b c hn r ha i j).2.symm.trans he.2.2
  exact Nat.one_ne_zero (congrArg Prod.snd hv)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
