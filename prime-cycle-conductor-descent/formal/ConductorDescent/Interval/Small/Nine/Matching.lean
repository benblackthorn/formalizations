module

public import ConductorDescent.Interval.Small.Nine.LagRead
public import ConductorDescent.Interval.Small.Nine.Runs

/-!
# What the quotient and lift equations imply for a pair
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
/-- Score in a fixed ordering of the three lateral shifts. -/
@[expose]
def total (t : ℤ) (f : Fin 3 → ℤ) (i : Fin 3) : ℤ := 19*t + 127*f i + 977*f (i+1)

/-- Median of the weighted sums as the three lateral shifts are cyclically reordered. -/
@[expose]
def invariant (t : ℤ) (f : Fin 3 → ℤ) :=
  middle (total t f 0) (total t f 1) (total t f 2)

theorem invariant_neg (t : ℤ) (f : Fin 3 → ℤ) :
    invariant (-t) (fun i => -f i) = -invariant t f := by
  have eq (i : Fin 3) : total (-t) (fun j => -f j) i = -total t f i := by
    unfold total
    ring
  simp only [invariant, eq, middle_neg]

theorem rotate (f : Fin 3 → ℤ) (i : Fin 3) :
    middle (f (i+0)) (f (i+1)) (f (i+2)) = middle (f 0) (f 1) (f 2) := by
  fin_cases i
  · rfl
  · exact (middle_rot (f 0) (f 1) (f 2)).symm
  exact middle_rot (f 2) (f 0) (f 1)

theorem Layout.fine_read (h : IsPrimitiveRoot ξ 105) (hk : k ≠ 0) (legal : IsRow k A) :
    (l.draw m hm s.n s.hn).fine = invariant (score ξ probeWeight A (C.cell (0,1)))
      (fun i => score ξ probeWeight A (C.cell (1,i))) := by
  change liftMedian (l.draw m hm s.n s.hn).ordered l.b m.val l.jump.val = _
  let up := score ξ probeWeight A (C.cell (0,1))
  let f (i : Fin 3) := score ξ probeWeight A (C.cell (1,i))
  have eq (w : ℕ) :
      combined (l.draw m hm s.n s.hn).ordered l.b m.val l.jump.val w =
        total up f (l.shift + Fin.ofNat 3 w) := by
    rw [combined, total, l.up_read hm h hk legal, l.across_read hm h hk legal,
      l.across_read hm h hk legal]
    have plus : Fin.ofNat 3 (w+1) = Fin.ofNat 3 w + 1 := (Fin.ofNat_add _ (1 : Fin 3)).symm
    rw [plus, ← add_assoc l.shift]
  rw [liftMedian, eq, eq, eq]
  exact rotate (total up f) l.shift

end ConductorDescent.Interval.Small.NineSites
