module

public import ConductorDescent.Interval.NineteenSolitary
import ConductorDescent.Interval.NineteenFullCuts
import ConductorDescent.Interval.NineteenCancel
import ConductorDescent.SmallNorm.InverseCounts

/-!
# At most four solitary directed pairs

In each row a solitary pair must meet its unique four-site
block. Orienting away from that block makes the residues exact.
Cancelling the four-site mask forces the other endpoint.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open Statements.Order19 renaming Edge → Arc, edges → arcs
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

namespace Solitary

variable {b : Bool} {i j x y : Fin 4} (h : Solitary H q (b,i,j))
include h

theorem touches (big : Major H q) : H.mark b = i ∨ H.mark b = j := by
  by_contra! bad
  exact full_cuts H.pair.size (H.disjoint _ h.diff)
    (by rw [H.width, ite_eq_right bad.1]) (by rw [H.width, ite_eq_right bad.2])
    (h.congruent big)

private theorem target (big : Major H q) (mark : H.mark b = i)
    (g : Solitary H q (b,i,y)) : j = y := by
  have small : (H.block b i).card = 4 := by rw [H.width, ite_eq_left mark]
  have same : H.block b j = H.block b y := by
    apply cancel_four H.pair.size small
    intro t
    have bound (r : Fin 4) : cuts (H.block b i) (H.block b r) t < 5 :=
      lt_of_le_of_lt (card_filter_le _ _) (by omega)
    rw [← Nat.mod_eq_of_lt (bound j), ← Nat.mod_eq_of_lt (bound y), ← h.count, ← g.count]
    by_cases ne : t = 1
    · rw [ne, away_identity H.pair.odd.pos H.pair.row H.pair.swap.row h.ne,
        away_identity H.pair.odd.pos H.pair.row H.pair.swap.row g.ne]
    obtain ⟨_,pack⟩ := H.pair.lag ne
    rw [h.clean.residue big pack, g.clean.residue big pack]
  by_contra diff
  have pos : 0 < (H.block b j).card := by rw [H.width]; split <;> decide
  obtain ⟨z,hz⟩ := card_pos.mp pos
  exact disjoint_left.mp (H.disjoint b diff) hz (same ▸ hz)

theorem unique (big : Major H q) (g : Solitary H q (b,x,y))
    (side : (H.mark b = i) ↔ (H.mark b = x)) : (i,j) = (x,y) := by
  rcases h.touches big with left | right
  · have eq := left.symm.trans (side.mp left)
    subst x
    exact Prod.ext rfl (h.target big left g)
  have low : H.mark b ≠ i := fun eq => h.diff (eq.symm.trans right)
  have eq := right.symm.trans ((g.touches big).resolve_left (mt side.mpr low))
  subst y
  exact Prod.ext (h.reverse.target big right g.reverse) rfl

end Solitary

theorem Major.solitary (big : Major H q) :
    (arcs.filter fun e => Solitary H q e).card ≤ 4 := by
  let f (e : Arc) : Bool × Bool := (e.1,decide (H.mark e.1 = e.2.1))
  have inj : Set.InjOn f ↑(arcs.filter fun e => Solitary H q e) := by
    rintro ⟨b,i,j⟩ h ⟨d,x,y⟩ g eq
    have head : b = d := (Prod.mk.inj eq).1
    subst d
    have side : H.mark b = i ↔ H.mark b = x := by
      simpa only [decide_eq_decide] using (Prod.mk.inj eq).2
    exact Prod.ext rfl ((mem_filter.mp h).2.unique big (mem_filter.mp g).2 side)
  exact (card_le_card_of_injOn f (fun _ _ => mem_univ _) inj).trans
    (by rw [card_univ]; decide)

end ConductorDescent.Interval.Nineteen
