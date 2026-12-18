module

public import ConductorDescent.Interval.StrictEven
import ConductorDescent.Interval.Order22Parity
import ConductorDescent.Interval.Order22Saturation

/-!
# Descent at order twenty-two

The singleton case has a complete edge budget and therefore
even multiplicities on the full edges. The inverse-pair
argument gives an odd multiplicity instead.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

open SmallNorm

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem impossible (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 22)
    (pair : (A, B) ∈ legendrePairs k G) (l : Strict.Triple k 7 A) (r : Strict.Triple k 7 B) :
    False := by
  obtain ⟨U⟩ := table n l
  obtain ⟨V⟩ := table n r
  have sat := saturated ko least n pair l r U V
  have left : Apart U := fun i j ne => sat.nontrivial (.inl (i, j))
    (inl_mem_disjSum.mpr (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, ne⟩))
  have right : Apart V := fun i j ne => sat.nontrivial (.inr (i, j))
    (inr_mem_disjSum.mpr (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, ne⟩))
  obtain ⟨z, diff, i, odd⟩ := parity ko (three ko.pos.ne' pair.1 left)
    (three ko.pos.ne' pair.2.1 right) (by
      intro z
      rw [← singleton_degrees ko.pos.ne' pair.1 pair.2.1 left right]
      exact sat.threes z)
  rw [← full_degrees ko.pos.ne' pair.1 pair.2.1 left right diff] at odd
  have := sat.pairs z
  omega

theorem result (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 22)
    (ft : FeitThompson G) (some : (legendrePairs k G).Nonempty) : Assembly.Result k 7 G := by
  refine conclude ko least (by omega) ft ?_ some
  intro A B pair sa sb
  rcases Strict.reduce ko least (by omega) (by omega) ⟨11, by omega⟩ pair sa sb with
    done | ⟨_, q, r, l, h⟩
  · exact done
  have := l.choices
  have := h.choices
  have := l.length
  have := h.length
  obtain rfl : q = 7 := by omega
  obtain rfl : r = 7 := by omega
  exact (impossible ko least n pair l h).elim

end ConductorDescent.Interval.Order22
