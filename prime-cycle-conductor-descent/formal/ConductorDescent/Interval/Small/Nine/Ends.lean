module

public import ConductorDescent.Interval.Small.Nine.Matching
import Mathlib.GroupTheory.PGroup

/-!
# Two compatible signed rows already use the fifth roots
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


theorem fifth_rows (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 9)
    (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    IsRow 5 A ∧ IsRow 5 B := by
  let := IsPGroup.commGroupOfCardEqPrimeSq (G := G) (p := 3)
    (by rw [Nat.card_eq_fintype_card, size]; decide)
  obtain ⟨m, hm, ⟨C⟩⟩ := grid_of_card size
  let ξ := root 105
  have h : IsPrimitiveRoot ξ 105 := root_primitive 105 (by decide)
  obtain ⟨s⟩ := lettering (signed_lists h ho least size pair.1 sa)
  obtain ⟨t⟩ := lettering (signed_lists h ho least size pair.2.1 sb)
  obtain ⟨l⟩ := arrange (s.zero C)
  obtain ⟨r⟩ := arrange (t.zero C)
  have opposite {i : Fin 3 × Fin 3} (hi : i ≠ (0,0)) :
      score ξ probeWeight A (C.cell i) = -score ξ probeWeight B (C.cell i) := by
    apply eq_neg_of_add_eq_zero_left
    exact cancel ho pair (cosets ho least size pair.1 sa)
      (cosets ho least size pair.2.1 sb) h tested
      (fun eq => hi (C.cell.injective (eq.trans C.base.symm)))
  have across (i : Fin 3) :
      score ξ probeWeight A (C.cell (1,i)) = -score ξ probeWeight B (C.cell (1,i)) :=
    opposite (by simp)
  have up : score ξ probeWeight A (C.cell (0,1)) = -score ξ probeWeight B (C.cell (0,1)) :=
    opposite (by decide)
  have q : (l.draw m hm s.n s.hn).coarse = -(r.draw m hm t.n t.hn).coarse := by
    rw [l.coarse_read hm h ho.pos.ne' pair.1, r.coarse_read hm h ho.pos.ne' pair.2.1]
    simp only [across, sum_neg_distrib]
  have u : (l.draw m hm s.n s.hn).fine = -(r.draw m hm t.n t.hn).fine := by
    rw [l.fine_read hm h ho.pos.ne' pair.1, r.fine_read hm h ho.pos.ne' pair.2.1, up]
    simp only [across]
    exact invariant_neg _ (fun i => score ξ probeWeight B (C.cell (1,i)))
  have force := Drawing.forced complete q u
  exact ⟨s.fifth h force.1, t.fifth h force.2⟩

end ConductorDescent.Interval.Small.NineSites
