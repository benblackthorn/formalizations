module

public import Cyc22DigitsLabelCentralFlatQuadPivot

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

open C22Digits.Center (scale_ne sign_ne)

theorem swap_slit (r a x : F) (y : Quartet) (i : Fin 3) :
    sign (changeKey r a x - changeKey r a y.1) -
      sign (changeKey r a x - changeKey r a (y.2 i)) =
      sign a * (slit y x i : ℂ) := by
  rw [sign_shift,sign_shift,sign_swap y.1 x,sign_swap (y.2 i) x]
  simp only [slit,Int.cast_sub,intTone_cast]
  ring

theorem mirror_slit (r a : F) (t y : Quartet) (z : Four ℂ) (i : Fin 3) :
    row4 (shift4 r a t) z (changeKey r a y.1) -
      row4 (shift4 r a t) z (changeKey r a (y.2 i)) =
    sign a * (z.1 * embed3 (slit y t.1) i +
      z.2 0 * embed3 (slit y (t.2 0)) i + z.2 1 * embed3 (slit y (t.2 1)) i +
      z.2 2 * embed3 (slit y (t.2 2)) i) := by
  simp only [row4,point,changeThree,act,embed3]
  have he (x : F) := swap_slit r a x y i
  rw [mul_add,mul_add,mul_add]
  rw [mul_left_comm (sign a) z.1,mul_left_comm (sign a) (z.2 0),
    mul_left_comm (sign a) (z.2 1),mul_left_comm (sign a) (z.2 2)]
  simp only [← he]
  ring

theorem void_plane (ha : a ≠ 0) (hn : h ≠ k) (ht : Separated t)
    (p : HWord q h k (shift4 r a t) (positions (shift4 r a y)) z τ) :
    br (slit y (t.2 0)) (slit y (t.2 1)) (slit y (t.2 2)) = 0 := by
  refine pivot_cut (shift_clean r ha ht) (sub_ne_zero.mpr hn.symm) p.ne p.twin
    (slit y t.1) _ _ _ ?_
  intro i
  have h₀ := p.off _ (Finset.mem_insert_self _ _)
  have hi := p.off _ (Finset.mem_insert_of_mem (in_sites _ i))
  have hh := sub_eq_zero.mpr (h₀.trans hi.symm)
  rw [add_sub_add_right_eq_sub,← mul_sub] at hh
  have he := (mul_eq_zero.mp hh).resolve_left (scale_ne q (tone_ne _))
  rw [mirror_slit r a t y z i] at he
  exact (mul_eq_zero.mp he).resolve_left (sign_ne ha)

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
