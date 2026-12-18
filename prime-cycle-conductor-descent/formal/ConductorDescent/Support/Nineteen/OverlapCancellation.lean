module

public import ConductorDescent.Statements.NineteenEdges
import ConductorDescent.Interval.NineteenCancel
import ConductorDescent.Interval.NineteenFullCuts
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.ListCycles

/-!
# Four-site cancellation and the obstruction for disjoint five-sets
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Boundary

private theorem fourier (U : Finset Time) (hU : U.card = 4) (χ : Time →* ℂ) :
    ∑ x ∈ U, χ x ≠ 0 := by
  intro zero
  let g := fun x : U => χ (x : Time)
  have size : (rowBag g).card = 4 := by rw [card_rowBag,Fintype.card_coe,hU]
  have van : (rowBag g).sum = 0 := by
    change (∑ x : U, χ (x : Time)) = 0
    exact (Finset.sum_attach U (⇑χ)).trans zero
  have letters : IsRow 19 g := by
    intro x
    change χ (x : Time) ^ 19 = 1
    have p : (x : Time) ^ Fintype.card Time = 1 := pow_card_eq_one
    rw [size_time] at p
    rw [← map_pow,p,map_one]
  have cyc := Interval.cycles_of_two_primes (k := 19) (p := 19) (q := 19) (by decide)
    (fun _ hp hd => .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
    (letters_rowBag g letters) van
  have odd := Cycles.odd_of_short (by decide) cyc (by omega)
    (by rw [size,(show Nat.Prime 19 by decide).minFac_eq]; decide)
  rw [size] at odd
  exact (by decide : ¬ Odd 4) odd

private theorem overlap_eq (U V : Finset Time) (t : Time) :
    Order19.overlap U V t = Interval.cuts U V t := by
  unfold Order19.overlap Interval.cuts
  congr 1
  ext x
  simp

end Order19

/-- A four-set has nonvanishing Fourier transform and cancels from all the
overlaps. Two disjoint five-sets cannot have inverse-symmetric overlaps modulo five. -/
theorem block_overlaps_at_nineteen :
  (∀ U : Finset Time, U.card = 4 →
    (∀ χ : Time →* ℂ, ∑ x ∈ U, χ x ≠ 0) ∧
    ∀ V W : Finset Time, (∀ t, overlap U V t = overlap U W t) → V = W) ∧
  ∀ U V : Finset Time, U.card = 5 → V.card = 5 → Disjoint U V →
    ¬ ∀ t, overlap U V t⁻¹ % 5 = overlap U V t % 5 := by
  constructor
  · intro U hu
    refine ⟨fourier U hu,fun V W same => ?_⟩
    apply Interval.Nineteen.cancel_four size_time hu
    intro t
    rw [← overlap_eq,← overlap_eq,same]
  intro U V hu hv dis same
  apply Interval.Nineteen.full_cuts size_time dis hu hv
  intro t
  rw [← overlap_eq,← overlap_eq,same]

theorem block_overlaps_at_nineteen_statement : BlockOverlapsAtNineteen :=
  block_overlaps_at_nineteen

end ConductorDescent.Statements
