module

public import Cyc22DigitsLabelCentralFlatJetDuoReduceFour
import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- Weighted quadratic arc from two residues and a moving third site. -/
abbrev portion (Q u v x : F) := Q*squareArc (u+v) (u^2+v^2) x
/-- Weighted cubic arc from two residues and a moving third site. -/
abbrev third (U u v x : F) := U*cubeArc (u+v) (u^2+v^2) (u^3+v^3) x
/-- Quadratic form with diagonal weight six and mixed weight fifteen. -/
abbrev hinge (A B : F) := 6*(A^2+B^2)+15*A*B

/-- Sum of the upper and gap quadratic contributions. -/
abbrev quad (y t : Labels) (u v h k x : F) :=
  portion (sqr y) u v x + portion (sqr t) h k x
/-- Difference of the upper and gap cubic contributions. -/
abbrev skew (y t : Labels) (u v h k x : F) :=
  third (cub y) u v x - third (cub t) h k x
/-- Quadratic form applied to the two second-moment contributions. -/
abbrev quart (y t : Labels) (u v h k x : F) :=
  hinge (portion (sqr y) u v x) (portion (sqr t) h k x)

theorem narrow_quad (N : Keys) (y t : Labels) (u v h k : F) :
    Narrow N u v h k (quad y t u v h k) :=
  ((narrow_square N u v h k _ _ _).times (sqr y)).plus
    ((narrow_square N u v h k _ _ _).times (sqr t))

theorem narrow_skew (N : Keys) (y t : Labels) (u v h k : F) :
    Narrow N u v h k (skew y t u v h k) := by
  have a : Narrow N u v h k (third (cub y) u v) :=
    (narrow_cube N u v h k _ _ _ _).times (cub y)
  have b : Narrow N u v h k (third (cub t) h k) :=
    (narrow_cube N u v h k _ _ _ _).times (cub t)
  have he : skew y t u v h k =
      fun x => third (cub y) u v x + -1*third (cub t) h k x := by
    funext x
    rw [skew,neg_one_mul,sub_eq_add_neg]
  rw [he]
  exact a.plus (b.times (-1))

theorem narrow_pair (N : Keys) (u v h k Q a b P r s : F) :
    Narrow N u v h k (fun x => portion Q a b x*portion P r s x) := by
  have ht : Narrow N u v h k (fun x =>
      squareArc (a+b) (a^2+b^2) x*squareArc (r+s) (r^2+s^2) x) :=
    narrow_product _ _ _ _ _ _ _ _ _ _ _
  have he : (fun x => portion Q a b x*portion P r s x) = fun x =>
      Q*P*(squareArc (a+b) (a^2+b^2) x*squareArc (r+s) (r^2+s^2) x) := by
    funext x
    unfold portion
    exact mul_mul_mul_comm _ _ _ _
  rw [he]
  exact ht.times _

theorem narrow_quart (N : Keys) (y t : Labels) (u v h k : F) :
    Narrow N u v h k (quart y t u v h k) := by
  have a := narrow_pair N u v h k (sqr y) u v
  have b := narrow_pair N u v h k (sqr t) h k
  have he := (((a (sqr y) u v).plus (b (sqr t) h k)).times 6).plus
    ((a (sqr t) h k).times 15)
  have hf : quart y t u v h k = fun x =>
      6*(portion (sqr y) u v x*portion (sqr y) u v x+
        portion (sqr t) h k x*portion (sqr t) h k x)+
      15*(portion (sqr y) u v x*portion (sqr t) h k x) := by
    funext x
    rw [quart,hinge,pow_two,pow_two,mul_assoc (15 : F)]
  rw [hf]
  exact he

theorem centered_lenses (hy : mean y = 0) (ht : mean t = 0)
    (m : Duo u v h k N) (hs : Tests y t (duoRate N u v h k))
    (hp : duoRate N u v h k (finalTest y t) = 0) :
    lens N u v h k (quad y t u v h k) = 0 ∧
    lens N u v h k (skew y t u v h k) = 0 ∧
    lens N u v h k (quart y t u v h k) = 0 := by
  have ha : sliceRate u v h k (test 2 y t) = quad y t u v h k := by
    funext x
    change 8*(driftPhase y t ![u,v,x] ![h,k,x])^2+
      quadratic y t ![u,v,x] ![h,k,x] = _
    rw [duo_phase,hy,ht,quadratic,square_arc,square_arc]
    unfold quad portion
    simp only [zero_mul,sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hb : sliceRate u v h k (test 3 y t) = fun x => 6*skew y t u v h k x := by
    funext x
    change 40*(driftPhase y t ![u,v,x] ![h,k,x])^3+
      15*driftPhase y t ![u,v,x] ![h,k,x]*quadratic y t ![u,v,x] ![h,k,x]+
      6*cubic y t ![u,v,x] ![h,k,x] = _
    rw [duo_phase,hy,ht,cubic,cube_arc,cube_arc]
    unfold skew third
    simp only [zero_mul,sub_zero,mul_zero,zero_pow (by decide : 3 ≠ 0),zero_add]
  have hc : sliceRate u v h k (finalTest y t) = quart y t u v h k := by
    funext x
    rw [sliceRate,finalTest,duo_phase,hy,ht,square_arc,square_arc]
    unfold fourthTest quart hinge portion
    simp only [zero_mul,sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),zero_add]
  refine ⟨by rw [← ha]; exact lens_read m (hs 2),?_,by rw [← hc]; exact lens_read m hp⟩
  apply mul_left_cancel₀ (by decide : (6 : F) ≠ 0)
  rw [mul_zero]
  refine Eq.trans ?_ (lens_read m (hs 3))
  rw [hb,lens,lens,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
