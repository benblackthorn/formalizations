module

import Cyc22PaleyEightNoSpareCommon
public import Cyc22PaleyEightNoSpareThreePanels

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

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {x : Row F} {m : CentralFold.TripleJets.Labels}

theorem Panels.separate (f : Panels X Y C D) (w : ChannelsAt q X Y C D A B) :
    Zeros D (ft q A) ∧ Zeros D (ft q B) := by
  have e : Zeros D (ft q B) :=
    fun z hz => shared_zero w (Finset.mem_inter.mpr ⟨f.sub hz,hz⟩)
  refine ⟨?_,e⟩
  intro z hz
  have k := w.plus z (f.sub hz)
  rwa [ft_add,Pi.add_apply,e z hz,add_zero] at k

theorem Panels.both_live (f : Panels X Y C D) (w : ChannelsAt q X Y C D A B) :
    A ≠ 0 ∧ B ≠ 0 := by
  have z : Zeros C (ft q (A+B)) := w.plus
  constructor
  · intro a
    rw [a,zero_add] at z
    exact w.nontrivial ⟨a,prime_cut w.right z (by rw [f.y,f.c]; decide)⟩
  intro b
  rw [b,add_zero] at z
  exact w.nontrivial ⟨prime_cut w.left z (by rw [f.x,f.c]; decide),b⟩

theorem away_three (h : Within X A) (n : A ≠ 0) (a : X.card = 4)
    (z : Zeros D (ft q A)) (d : D.card = 3) {v : F} (e : v ∉ D) :
    ft q A v ≠ 0 := by
  intro p
  refine n (prime_cut (q := q) (C := insert v D) h ?_ ?_)
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | k
    · exact p
    exact z i k
  rw [Finset.card_insert_of_notMem e,d,a]

theorem transform_pivot (i : Indexed x X) (a : X.card = 4)
    (h : Within X A) (n : A ≠ 0) (z : Zeros D (ft q A)) (e : Sites m = D)
    (v w : F) :
    ft q A v * minor q x m w = ft q A w * minor q x m v := by
  have r := read_wave q i a h
  have active : A ∘ x ≠ 0 := by
    intro l
    apply n
    funext s
    by_contra hs
    have b := h s hs
    rw [← i] at b
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b
    exact hs (congrFun l j)
  have t (j : Fin 3) : read (A ∘ x) (waveRow q x (m j)) = 0 := by
    rw [r]
    exact z _ (by rw [← e]; exact in_sites m j)
  rw [minor_blade,minor_blade,← r v,← r w]
  exact three_pivot active (t 0) (t 1) (t 2) _ _

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
