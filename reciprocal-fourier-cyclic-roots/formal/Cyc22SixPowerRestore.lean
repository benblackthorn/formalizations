module

public import Cyc22SixPowerOrient
public import Cyc22SquareKeys
public import Cyc22SevenFitInsert

/-! The two actual channels extend one ordered physical mask. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V W : Shore}

/-- Fixed five-site layer with two common sites and one specified new site on the other. -/
structure Window (C D C' E : Keys) (t : F) : Prop where
  fixed : C' = C
  width : C.card = 5
  common : 2 ≤ (D ∩ E).card
  added : t ∈ E
  absent : t ∉ D

/-- Window condition allowing either column parity to be fixed. -/
@[expose] def PairOfWindows (V W : Shore) (t : F) : Prop :=
  Window (keys V 0) (keys V 1) (keys W 0) (keys W 1) t ∨
  Window (keys V 1) (keys V 0) (keys W 1) (keys W 0) t

theorem joint_channels (hu : U.card = 8) (hm : majority U = 6) (hd : doubles U = 2)
    (hv : (c22OrderedFourierMinor q U V).rank < U.card)
    (hw : (c22OrderedFourierMinor q U W).rank < U.card)
    {t : F} (ht : PairOfWindows V W t) :
    ∃ A B, ChannelsAt q (keys U 0) (keys U 1)
      (keys V 0 ∪ keys W 0) (keys V 1 ∪ keys W 1) A B := by
  obtain ⟨A, B, v⟩ := physical_channels hv
  obtain ⟨A', B', w⟩ := physical_channels hw
  have hs := (key_total U).trans hu
  have hc := (key_majority U).trans hm
  have hi := (key_inter U).trans hd
  refine ⟨A, B, ?_⟩
  unfold PairOfWindows at ht
  rcases ht with ht | ht
  · rw [ht.fixed] at w ⊢
    have eu : ∀ S : Keys, S ∪ S = S := fun S => by ext; simp
    rw [eu]
    exact gain_union v w hs hc hi ht.width ht.common
  · rw [ht.fixed] at w ⊢
    have eu : ∀ S : Keys, S ∪ S = S := fun S => by ext; simp
    rw [eu]
    exact gain_union_left v w hs hc hi ht.width ht.common

theorem insert_keys {i : Fin 22} (hi : i ∈ W) (s : Fin 2) :
    keys (insert i V) s ⊆ keys V s ∪ keys W s := by
  intro t ht
  apply Finset.mem_union.mpr
  rcases Finset.mem_insert.mp (mem_keys.mp ht) with he | he
  · exact Or.inr (mem_keys.mpr (by rw [he]; exact hi))
  · exact Or.inl (mem_keys.mpr he)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
