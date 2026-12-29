module

public import Cyc22SquareKeelCompass

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem recover_two {u v x y z t : Key}
    (h : x*t-y*z≠0) (f : u*x+v*y=0) (g : u*z+v*t=0) :
    u=0 ∧ v=0 := by
  have a : u*(x*t-y*z)=0 := by
    calc
      _ = (u*x+v*y)*t - (u*z+v*t)*y := by ring
      _ = 0 := by rw [f,g,zero_mul,zero_mul,sub_zero]
  have b : v*(x*t-y*z)=0 := by
    calc
      _ = (u*z+v*t)*x - (u*x+v*y)*z := by ring
      _ = 0 := by rw [f,g,zero_mul,zero_mul,sub_zero]
  exact ⟨(mul_eq_zero.mp a).resolve_right h,(mul_eq_zero.mp b).resolve_right h⟩

theorem four_decide {a b c d : Key} {F G v : Key → Key} {s : ℕ}
    (ne : Four a b c d) (ord : 2≤s)
    (k : ∀ i : ℕ, i<s → moments {a,b,c,d} v i=0)
    (f : quiet {a,b,c,d} v F) (g : quiet {a,b,c,d} v G)
    (h : area F G a b c d ≠ 0) : ∀ z∈({a,b,c,d} : Finset Key), v z=0 := by
  unfold area at h
  obtain ⟨u,w⟩ := recover_two h
    (reduce_pair ne (quiet_secant ord k f a b)) (reduce_pair ne (quiet_secant ord k g a b))
  apply last_two (a:=a) (b:=b) ord k
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    rcases hi with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · intro i hi na nb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases (hi.resolve_left na).resolve_left nb with rfl|rfl
    · exact u
    · exact w

end Keel

end Regular

end Grading

end Cyc22.Rect
