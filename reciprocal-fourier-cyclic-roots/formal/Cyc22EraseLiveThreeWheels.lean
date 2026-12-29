module

public import Cyc22EraseLiveThreeShared

public section

/- An ordered row appears once in this test. Loose contains four deliberate
   decoys: passing the cubic equations is not a certificate of a visit. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Moment

/-- A triad and a dyad specifying a row in the recovery table. -/
abbrev RailRow := Triad × Dyad
/-- Explicit list of rigid zero-slope rows. -/
abbrev Rigid (p : RailRow) :=
  p = ((3,6,9),5,7) ∨
  p = ((2,6,10),3,9) ∨
  p = ((2,4,6),7,8) ∨
  p = ((6,8,10),4,5) ∨
  p = ((4,5,10),8,9) ∨
  p = ((2,7,8),3,4)

/-- Explicit list of candidate rows for the nonzero-slope case. -/
abbrev Loose (p : RailRow) :=
  p = ((7,8,9),2,3) ∨
  p = ((3,4,5),9,10) ∨
  p = ((5,6,7),9,10) ∨
  p = ((5,6,7),2,3) ∨
  p = ((8,9,10),2,4) ∨
  p = ((2,3,4),8,10) ∨
  p = ((3,4,9),5,10) ∨
  p = ((3,8,9),2,7)

/-- Avoidance of all three entries of a fixed triad. -/
abbrev safeKey (b : Triad) (x : Axis) :=
  x ≠ b.1 ∧ x ≠ b.2.1 ∧ x ≠ b.2.2

/-- Ordered dyad outside the triad with vanishing dyad-product sum. -/
abbrev onTrack (b : Triad) (r : Dyad) :=
  r.1.val < r.2.val ∧ r.1 ≠ 0 ∧ r.1 ≠ 1 ∧ safeKey b r.1 ∧ safeKey b r.2 ∧
    sm b r = 0

/-- Rigid or loose classification for dyads reconstructed from a free residue. -/
@[expose] def wheel (b : Triad) : Prop :=
  ∀ l : Axis,
    let r := choosePair b l
    onTrack b r → ((sl b r = 0 → Rigid (b,r)) ∧
      (sl b r ≠ 0 → anyColumn (coeffs b r) → Loose (b,r)))

theorem pass_wheel {b : Triad} {M : Finset Axis} {r : Dyad} {y : Axis} {s : Triad}
    (z : wheel b) (sep : Separate b) (mu : M = Triple.triple b)
    (legal : Legal r M y s) (inc : r.1.val < r.2.val) (zero : sm b r = 0) :
    (sl b r = 0 → Rigid (b,r)) ∧
      (sl b r ≠ 0 → anyColumn (coeffs b r) → Loose (b,r)) := by
  have away (x : Axis) (m : x ∈ Triple.pair r) : safeKey b x := by
    have ne : x ∉ M := fun e => Finset.disjoint_left.mp legal.qm m e
    rw [mu] at ne
    exact ⟨fun e => ne (by rw [e]; simp [Triple.triple]),
      fun e => ne (by rw [e]; simp [Triple.triple]),
      fun e => ne (by rw [e]; simp [Triple.triple])⟩
  have e : b.1 ∉ Triple.pair P := fun t =>
    Finset.disjoint_left.mp legal.pm t (by rw [mu]; simp [Triple.triple])
  have d : r.1 ∉ Triple.pair P := fun t =>
    Finset.disjoint_left.mp legal.pq t (by simp [Triple.pair])
  obtain ⟨l,c⟩ := rail_index inc sep e zero
  have k : onTrack b r := ⟨inc,fun t => d (by rw [t]; simp [Triple.pair,P]),
    fun t => d (by rw [t]; simp [Triple.pair,P]),away _ (by simp [Triple.pair]),
    away _ (by simp [Triple.pair]),zero⟩
  rw [← c] at k ⊢
  exact z l k

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
