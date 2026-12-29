module

public import Cyc22DigitsLabelCentralFlatJetDuoTagHalf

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {s a r d S A R D : F}

theorem ordered_unit (hx : X.Cleanly) (hz : Z.Cleanly)
    (hy : X.UnitMeans) (ht : Z.UnitMeans) (ha : a ≠ 0) (hA : A ≠ 0)
    (hs : Same (X.travel s a r d) (Z.travel S A R D)) :
    s = S ∧ a = A ∧ sqr X.y = sqr Z.y := by
  obtain ⟨hm,hq,_⟩ := frame_stats (move_clean s ha hx.1) (move_clean S hA hz.1) hs.1
  have hu := (frame_stats (move_clean s ha hx.2.1) (move_clean S hA hz.2.1) hs.2.1).1
  simp only [change_mean,hy.1,ht.1,mul_zero,add_zero] at hm
  simp only [change_mean,hy.2,ht.2,mul_one,hm] at hu
  have hv : a = A := add_left_cancel hu
  rw [change_square,change_square,← hv] at hq
  exact ⟨hm,hv,mul_left_cancel₀ (pow_ne_zero 2 ha) hq⟩

theorem axial_unique : DistinctWords axial true := by
  intro w z s a r d S A R D ha hd hA hD hs
  obtain ⟨hy,hw,hn,_⟩ := axial_columns w
  obtain ⟨ht,hz,hN,_⟩ := axial_columns z
  obtain ⟨hh,hv,hq⟩ := ordered_unit (axial_clean w) (axial_clean z) hy ht ha hA hs
  have hr := (column_means (axial_clean w) (axial_clean z) hw hz ha (tilt_ne hd)
    hA (tilt_ne hD) hs).1
  have he : changeKeys r d (axial w).N = changeKeys R D (axial z).N := hs.2.2.2.2
  rw [hn,hN] at he
  exact ⟨axial_reads w z hq,hh,hv,hr,half_unique hd hD he⟩

theorem oblique_unique : DistinctWords oblique false := by
  intro w z s a r d S A R D ha hd hA hD hs
  obtain ⟨hy,hw,_,_,hn⟩ := oblique_columns w
  obtain ⟨ht,hz,_⟩ := oblique_columns z
  obtain ⟨hh,hv,hq⟩ := ordered_unit (oblique_clean w) (oblique_clean z) hy ht ha hA hs
  obtain ⟨hr,hk,_⟩ := column_means (oblique_clean w) (oblique_clean z) hw hz ha
    (tilt_ne hd) hA (tilt_ne hD) hs
  have hi := oblique_reads w z hq
  subst z
  exact ⟨rfl,hh,hv,hr,mul_right_cancel₀ hn hk⟩

theorem tags_separate {w : Fin 4} {z : Fin 3}
    (ha : a ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0)
    (hs : Same ((axial w).travel s a r d) ((oblique z).travel S A R D)) : False := by
  obtain ⟨_,hw,_,he⟩ := axial_columns w
  obtain ⟨_,hz,_,hn,_⟩ := oblique_columns z
  obtain ⟨_,ht,hg⟩ := column_means (axial_clean w) (oblique_clean z) hw hz ha hd hA hD hs
  rw [he,hg] at ht
  exact hn (mul_left_cancel₀ hD ht.symm)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
