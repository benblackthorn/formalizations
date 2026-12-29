module

public import Cyc22RectDigits

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {X Y M N : Finset Key}

/-- The two supports need not be disjoint, on either shore. In
particular a repeated column key is tested with both physical signs. -/
theorem residual (ord : Y.card≤X.card) (long : X.card≤M.card)
    (short : Y.card≤N.card) (cut : X.card≤10) :
    Change.free (rows X Y) (lower M N) := by
  apply (Change.free_iff (rows X Y) (lower M N)).mpr
  intro v law
  have ky : ∀ y ∈ Y, v (true,y)=0 := by
    apply moment_vanish Y (fun y => v (true,y))
    intro i hi
    have room : i<10 := by omega
    have a := long_digit law i (by omega) room
    have b := short_digit law i (by omega) room
    have z : (2:Key) * harmonic Y (fun y => v (true,y)) i = 0 := by
      calc
        _ = (harmonic X (fun x => v (false,x)) i + harmonic Y (fun y => v (true,y)) i) -
          (harmonic X (fun x => v (false,x)) i - harmonic Y (fun y => v (true,y)) i) := by ring
        _ = 0 := by rw [a,b,sub_zero]
    have vanish := (mul_eq_zero.mp z).resolve_left (by decide)
    rw [← remove_fact _ _ _ room,vanish,mul_zero]
  have kx : ∀ x ∈ X, v (false,x)=0 := by
    apply moment_vanish X (fun x => v (false,x))
    intro i hi
    have room : i<10 := by omega
    have a := long_digit law i (by omega) room
    have vanish : harmonic Y (fun y => v (true,y)) i=0 := by
      unfold harmonic
      exact Finset.sum_eq_zero fun y hy => by simp only [ky y hy,zero_mul]
    rw [vanish,add_zero] at a
    rw [← remove_fact _ _ _ room,a,mul_zero]
  intro t ht
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp h
    exact kx x m
  · obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact ky y m

end Cyc22.Rect
