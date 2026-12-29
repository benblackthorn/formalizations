module

public import Cyc22PaleyOppositeCell
public import Cyc22PaleyMotionLine
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem two_layers {y w : F} {X : Keys} (hn : y ≠ w)
    (hx : X = oppositeX.image (siteAffine (pairMotion y w hn))) :
    pack X {y,w} ∈ fullCell oppositeU ∧ pack {y,w} X ∈ fullCell oppositeU := by
  let g := pairMotion y w hn
  have he : c22OrbitMove g 0 oppositeU = pack X {y,w} := by
    rw [← pack_keys oppositeU,paley_opposite_keys.1,paley_opposite_keys.2.1,pack_move_zero]
    dsimp only [g]
    rw [pair_image,← hx]
  have ho : c22OrbitMove g 1 oppositeU = pack {y,w} X := by
    rw [← pack_keys oppositeU,paley_opposite_keys.1,paley_opposite_keys.2.1,pack_move_one]
    dsimp only [g]
    rw [pair_image,← hx]
  exact ⟨full_mem.mpr ⟨0,(c22OrbitLayer_mem _ _ _).mpr ⟨g,he⟩⟩,
    full_mem.mpr ⟨1,(c22OrbitLayer_mem _ _ _).mpr ⟨g,ho⟩⟩⟩

theorem same_col_cell {C D : Keys} {h : F} {k : Bool}
    (hc : recentre h C = colour k) (hd : recentre h D = colour (!k)) :
    pack C D ∈ fullCell tenV := by
  rw [show tenV = colCode (0,false) by decide,col_cell]
  refine Finset.mem_image.mpr ⟨(h,k),Finset.mem_univ _,?_⟩
  change pack (unshift h (colour k)) (unshift h (colour (!k))) = _
  rw [← hc,← hd,unshift_recentre,unshift_recentre]

theorem read_opposite {q : C22ProjectiveRoot} {X C D : Keys} {y w h : F}
    {A B : Signal} (hn : y ≠ w) (hx : X.card = 6) (s : OneHole C D h)
    (v : ChannelsAt q X {y,w} C D A B)
    (hs : ∀ z ∈ ({y,w} : Keys), ChannelsAt q X {z} C D A B → False) :
    (pack X {y,w},pack C D) ∈ oppositeCell ∧ (pack {y,w} X,pack C D) ∈ oppositeCell := by
  obtain ⟨hy,hw⟩ := both_pulses v hs
  obtain ⟨k,hc,hd⟩ := two_pulse_colour hn s v hw hx
  have ht := paired_line hn s v
  rw [hc,hd] at ht
  have he := forced_motion hn hx (mul_ne_zero hy (capWave_ne q _))
    (mul_ne_zero hw (capWave_ne q _)) ht
  obtain ⟨hu,hv⟩ := two_layers hn he
  have hf := same_col_cell hc hd
  exact ⟨Finset.mem_product.mpr ⟨hu,hf⟩,Finset.mem_product.mpr ⟨hv,hf⟩⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
