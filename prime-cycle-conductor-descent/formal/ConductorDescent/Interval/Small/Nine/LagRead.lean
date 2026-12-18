module

public import ConductorDescent.Interval.Small.Nine.Times

/-!
# The four lag equations read by the masks
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {ξ : ℂ} {m : Fin 3} {C : Grid G m}
variable {s : Letters ξ A} (l : Layout (s.coords C)) (hm : m.val < 2)
namespace Layout

variable (h : IsPrimitiveRoot ξ 105) (hk : k ≠ 0) (legal : IsRow k A)
include h hk legal

theorem up_read :
    internal (l.draw m hm s.n s.hn).ordered l.b =
      score ξ probeWeight A (C.cell (0,1)) := by
  rw [internal, score, ← l.times.sum_comp, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sameAt, l.letterIndex, l.letterIndex, s.lookup h hk legal, l.point, l.point,
    Fin.ofNat_val_eq_self, l.time_up]
  rfl

theorem across_read (w : ℕ) :
    external (l.draw m hm s.n s.hn).ordered l.b m.val l.jump.val w =
      score ξ probeWeight A (C.cell (1,l.shift + Fin.ofNat 3 w)) := by
  rw [external, score, ← l.times.sum_comp, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have low : (i.val+1)%3 = (i+1).val := rfl
  rw [acrossAt, low, l.letterIndex, l.letterIndex, s.lookup h hk legal, l.point, l.point,
    Fin.ofNat_val_eq_self, l.time_across]

theorem coarse_read :
    (l.draw m hm s.n s.hn).coarse =
      ∑ e : Fin 3, score ξ probeWeight A (C.cell (1,e)) := by
  rw [l.lifts]
  refine Fintype.sum_equiv (Equiv.addLeft l.shift) _ _ fun w => ?_
  rw [l.across_read hm h hk legal, Fin.ofNat_val_eq_self]
  rfl

end Layout

end ConductorDescent.Interval.Small.NineSites
