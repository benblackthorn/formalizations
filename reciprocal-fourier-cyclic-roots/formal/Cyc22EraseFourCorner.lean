module

public import Cyc22EraseFourAnchors

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

/-- Three by three determinant for the Schur comparison. -/
@[expose] def cubic {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

/-- Two by two determinant for the Schur comparison. -/
@[expose] def minorTwo {R : Type*} [CommRing R] (a b d e : R) : R := a*e - b*d

theorem singular {a b c d e f g h i x y z : ℂ}
    (ne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) (s : a*x+b*y+c*z=0)
    (t : d*x+e*y+f*z=0) (u : g*x+h*y+i*z=0) :
    cubic a b c d e f g h i = 0 := by
  by_contra n
  apply ne
  refine ⟨mul_left_cancel₀ n ?_,mul_left_cancel₀ n ?_,mul_left_cancel₀ n ?_⟩
  · calc
      _ = (e*i-f*h)*(a*x+b*y+c*z)+(c*h-b*i)*(d*x+e*y+f*z)+
            (b*f-c*e)*(g*x+h*y+i*z) := by unfold cubic; ring
      _ = _ := by rw [s,t,u]; ring
  · calc
      _ = (f*g-d*i)*(a*x+b*y+c*z)+(a*i-c*g)*(d*x+e*y+f*z)+
            (c*d-a*f)*(g*x+h*y+i*z) := by unfold cubic; ring
      _ = _ := by rw [s,t,u]; ring
  · calc
      _ = (d*h-e*g)*(a*x+b*y+c*z)+(b*g-a*h)*(d*x+e*y+f*z)+
            (a*e-b*d)*(g*x+h*y+i*z) := by unfold cubic; ring
      _ = _ := by rw [s,t,u]; ring

theorem corner {a b c d e f g h i x y z r : ℂ}
    (ne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) (s : a*x+b*y+c*z=0)
    (t : d*x+e*y+f*z=0) (u : 2*(g*x+h*y+i*z) = r*z) :
    2*cubic a b c d e f g h i = r*minorTwo a b d e := by
  have v : (2*g)*x + (2*h)*y + (2*i-r)*z = 0 := by
    calc
      _ = 2*(g*x+h*y+i*z) - r*z := by ring
      _ = _ := sub_eq_zero.mpr u
  have w := singular ne s t v
  apply sub_eq_zero.mp
  calc
    _ = cubic a b c d e f (2*g) (2*h) (2*i-r) := by unfold cubic minorTwo; ring
    _ = 0 := w

/-- Corner-weight relation between the full determinant and its leading minor. -/
@[expose] def Corrected {R : Type*} [CommRing R] (D : Key → Key → R) (j l b d c : Key)
    (cornerWeight : R) : Prop :=
  2 * cubic (D j b) (D j d) (D j c) (D l b) (D l d) (D l c) (D c b) (D c d) (D c c) =
    cornerWeight * minorTwo (D j b) (D j d) (D l b) (D l d)

theorem Signal.corrected {q : ℂ} {w : MapKey} {p : LayerPair} {M : Finset Key} {y z : Line}
    {c a b d v j l : Key} (s : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (i : Slots p c a b d) (t : Slots p.swap c v j l) :
    Corrected (edge q w M v a) j l b d c (11 * Sound.wave q w (fld c)) := by
  obtain ⟨e,f,g⟩ := s.anchored hq i t
  unfold act at e f g
  exact corner (s.nontrivial hq i) e f g

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
