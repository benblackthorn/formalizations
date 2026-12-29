module

public import Cyc22SquareKeelMinor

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

variable {M N X Y : Finset Key}

theorem test_free (x : X.card≤10) (y : Y.card≤X.card) (m : M.card≤X.card)
    (hp : permits M N X.card Y.card) : Change.free (Cyc22.Rect.rows M N) (lower X Y) := by
  intro w k
  let u : Key → Key := fun a => w (false,a)
  let v : Key → Key := fun a => w (true,a)
  have eq : ∀ i : ℕ, i<X.card → moments M u i + moments N v i=0 :=
    fun i h => sum_digits k i h (by omega)
  have kv : ∀ n∈N, v n=0 := by
    apply hp v
    · exact fun i h => small_digits k i (by omega) h (by omega)
    · intro i h
      have z := damp_both M N u v X.card eq M i h
      rwa [damp_here,zero_add] at z
  have ku : ∀ a∈M, u a=0 := by
    apply moment_vanish M u
    intro i hi
    have z : moments N v i=0 :=
      Finset.sum_eq_zero fun t ht => by rw [kv t ht,zero_mul]
    have a := eq i (by omega)
    rwa [z,add_zero] at a
  intro t ht
  rcases Finset.mem_union.mp ht with a|a
  · obtain ⟨s,e,rfl⟩ := Finset.mem_image.mp a
    exact ku s e
  · obtain ⟨s,e,rfl⟩ := Finset.mem_image.mp a
    exact kv s e

end Keel

end Regular

end Grading

end Cyc22.Rect
