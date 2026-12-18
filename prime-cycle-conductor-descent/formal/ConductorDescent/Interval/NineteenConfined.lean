module

import ConductorDescent.Interval.NineteenEnergy
public import ConductorDescent.Interval.NineteenPentagonHits
import ConductorDescent.Interval.NineteenDirections
import ConductorDescent.Interval.NineteenFiveHits
import ConductorDescent.Interval.PowerImages

/-!
# A nonbase long cycle confines all four pentagons

Six distinct entries from the four pentagons force the projected
phase to be a fifth root. The directed triangle bound then improves
the supply from the pentagons to eight, including at most one entry
from within a pentagon.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

namespace Division

variable (P : Division k q s A)
include P

theorem companion (h : Pair k A B) (V : Quartet k B) (hz : z ∈ roots k)
    (ne : z ^ s ≠ 1) (sub : cycleBag s z ≤ rowBag (correctedList A B t)) :
    z ^ (5 * s) = 1 ∧ IsRow (5 * s) B := by
  have types := P.shape
  unfold Mixed at types
  have cop : s.Coprime 5 := (Nat.coprime_primes P.form.right (by decide)).mpr (by omega)
  have many := needed h.hk P.form.right hz ne sub
  have short := P.five_hits t P.form.right P.ne.symm (dvd_refl s) (dvd_refl s) ne
  have base := V.base_of_many t h.least cop hz (by omega)
  refine ⟨base,V.flat_of_many t cop base ?_⟩
  by_cases eq : q = 5
  · omega
  have diff : z ^ (q * s) ≠ 1 := by
    intro same
    rw [mul_comm q, pow_mul] at same
    rw [mul_comm 5, pow_mul] at base
    exact ne (coprime_roots ((Nat.coprime_primes P.form.left (by decide)).mpr eq) same base)
  have := (P.direction_cap h.least t (dvd_mul_right _ _) (dvd_mul_left _ _)
    P.form.right (dvd_mul_left _ _) hz diff).1
  omega

theorem collapse_long (h : Pair k A B) (V : Quartet k B) (hz : z ∈ roots k)
    (sub : cycleBag s z ≤ rowBag (correctedList A B t)) : z ^ (5 * s) = 1 := by
  by_cases base : z ^ s = 1
  · rw [mul_comm, pow_mul, base, one_pow]
  exact (P.companion h V hz base sub).1

theorem constrained (h : Pair k A B) (j : Pentagons k B) :
    IsRow (5 * s) B ∧ ∃ t : G, t ≠ 1 ∧ ∃ L,
      Packing k (rowBag (correctedList A B t)) L ∧ 2 ≤ L.count s ∧
      ∀ z ∈ roots k, cycleBag s z ≤ rowBag (correctedList A B t) → z ^ (5 * s) = 1 := by
  obtain ⟨V⟩ := j.quartet h.hk h.swap.row h.size
  obtain ⟨t,ne,L,pack,num,z,hz,diff,sub⟩ := P.extra h j
  exact ⟨(P.companion h V hz diff sub).2,t,ne,L,pack,num,
    fun _ e c => P.collapse_long h V e c⟩

end Division

end ConductorDescent.Interval.Nineteen
