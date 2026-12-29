module

public import Cyc22ReversePaleyDiagonal

/-! Rephase every weight once and keep all original shifts, including shifts in E. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Negative-frequency phase at twice the chosen scale. -/
noncomputable abbrev anchor (q : C22ProjectiveRoot) (k : F) : Signal :=
  fun e => phase q (2*k) (-e)

/-- Modulate the signal by the chosen phase. -/
noncomputable abbrev retag (q : C22ProjectiveRoot) (k : F) (w : Signal) : Signal :=
  fun e => w e * phase q k e

/-- Complex column of Paley signs at a fixed shift. -/
noncomputable abbrev column (t : F) : Signal :=
  fun e => (word e t : ℂ)

theorem phase_live (q : C22ProjectiveRoot) (k x : F) : phase q k x ≠ 0 :=
  capWave_ne q _

theorem retag_preimage (q : C22ProjectiveRoot) (k : F) (u : Signal) :
    ∃ w : Signal, retag q k w = u := by
  refine ⟨fun e => u e / phase q k e,?_⟩
  funext e
  exact div_mul_cancel₀ _ (phase_live q k e)

theorem retag_nonzero (q : C22ProjectiveRoot) (k : F) (w : Signal) :
    retag q k w ≠ 0 ↔ w ≠ 0 := by
  constructor
  · intro h hw
    apply h
    funext x
    simp [retag,hw]
  intro h hw
  apply h
  funext x
  exact (mul_eq_zero.mp (congrFun hw x)).resolve_right (phase_live q k x)

theorem retag_support (q : C22ProjectiveRoot) (k : F) (w : Signal) (E : Keys) :
    Within E (retag q k w) ↔ Within E w := by
  constructor
  · intro h x hx
    exact h x (mul_ne_zero hx (phase_live q k x))
  intro h x hx
  exact h x (fun e => hx (by simp [retag,e]))

theorem retag_first (q : C22ProjectiveRoot) (k : F) (w : Signal) :
    price (retag q k w) 1 = price w (phase q k) := by
  simp [price,retag]

theorem retag_second (q : C22ProjectiveRoot) (k : F) (w : Signal) :
    price (retag q k w) (anchor q k) = price w (fun e => phase q k (-e)) := by
  unfold price
  apply Finset.sum_congr rfl
  intro e _
  change w e * phase q k e * phase q (2*k) (-e) = _
  rw [mul_assoc]
  simp only [phase,SevenField.FiveSide.chi,← capWave_add,show k*e + 2*k*(-e) = k*(-e) by ring]

theorem retag_column (q : C22ProjectiveRoot) {k : F} (hk : k ≠ 0) (w : Signal) (t : F) :
    phase q k t * price w (restCol q k short t) =
      bias q k * price (retag q k w) (column t) -
      1/2*price w (phase q k) -
      phase q k (2*t)*price w (fun e => phase q k (-e)) := by
  simp only [price,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold retag column
  linear_combination w e * full_entry q hk e t

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
