module

public import Cyc22EraseLiveThreeGuard4

public section

/- Width-four row, width-three column, two row repeats. The finite key
   checks produce real simultaneous pullbacks of the three fixed masks. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Moment

variable {r : Dyad} {M : Finset Axis} {y : Axis} {s : Triad}

theorem screen4 (which : y = 2 ∨ y = 3) (inc : r.1.val < r.2.val)
    (ord : Rise s) (legal : Legal r M y s)
    (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0)
    (pass : Pass r M y s) (a : First.flat (stroke P r (I y) s M))
    (size : M.card = 2) : Located (Rkeys r M) (Ckeys y s) := by
  have eq : mass (I y) = mass s := by
    rcases pass.2 with e|e
    · exact e
    have k := e.1
    exact ((by decide : (2:ℕ) ≠ 3) (size.symm.trans k)).elim
  obtain ⟨⟨u,v⟩,ne,lt,mu⟩ := increasing_pair M size
  change M = {u,v} at mu
  have w : u ∈ M := by rw [mu]; simp
  have ex : u ∉ Triple.pair P := fun b => Finset.disjoint_left.mp legal.pm b w
  have er : r.1 ∉ Triple.pair P :=
    fun b => Finset.disjoint_left.mp legal.pq b (by simp [Triple.pair])
  have avoid (i : Axis) (e : i ∉ Triple.pair P) : i ≠ 0 ∧ i ≠ 1 :=
    ⟨fun b => e (by rw [b]; simp [Triple.pair,P]),
     fun b => e (by rw [b]; simp [Triple.pair,P])⟩
  have e := avoid u ex
  have d := avoid r.1 er
  have key : ∀ i j : Axis, i.val < j.val → i ≠ 0 → i ≠ 1 →
      i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by decide +kernel
  have c := contest ne mu legal a empty eq pass.1
  have nz : e2 (core (I y)) ≠ 0 :=
    normalized_e2 (keep_separate legal.first _) (centered _)
  have ns : e2 (core s) ≠ 0 :=
    normalized_e2 (keep_separate legal.last _) (centered _)
  have f := recover_pair ne c nz ns inc
  have h := rails (horizon which ord empty eq) (key u v lt e.1 e.2) v lt
  change recover (core (I y)) (core s) u v = r at f
  have j : Known ((y,s),u,v,r) := by
    rw [← f]
    apply h
    · rwa [f]
    · rw [f]; exact d.1
    · rw [f]; exact d.2
    · rw [f]; exact c
  rw [mu]
  exact reach (k := ((y,s),u,v,r)) j

/-- Coverage for disjoint triads with a three-element middle set. -/
@[expose] def Fifth : Prop :=
  ∀ (r : Dyad) (M : Finset Axis) (y : Axis) (s : Triad), (y = 2 ∨ y = 3) →
    r.1.val < r.2.val → Rise s → Legal r M y s → M.card = 3 →
    (Triple.triple (I y) ∩ Triple.triple s).card = 0 → Pass r M y s →
    First.flat (stroke P r (I y) s M) → Located (Rkeys r M) (Ckeys y s)

theorem remaining4 (other : Fifth) : DisjointTop := by
  intro r M y s which inc ord legal empty pass a
  rcases legal.cards with size|size
  · exact screen4 which inc ord legal empty pass a size
  · exact other _ _ _ _ which inc ord legal size empty pass a

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
