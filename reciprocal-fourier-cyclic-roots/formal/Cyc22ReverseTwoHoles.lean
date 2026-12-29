module

public import Cyc22ReverseTransform

/-! Both missing rows and every minority column impose equations on one weight. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Bilinear pairing of the weights with a test column. -/
@[expose] noncomputable def price (w R : Signal) : ℂ := ∑ e : F, w e * R e

/-- Wave sum over the given subset of residues. -/
@[expose] noncomputable def kernelY (q : C22ProjectiveRoot) (k : F) (Y : Keys)
    (u : F) : ℂ := ∑ y ∈ Y, phase q k (u*y)

/-- Translated wave sum corrected by half the order at the marked position. -/
@[expose] noncomputable def restCol (q : C22ProjectiveRoot) (k : F) (Y : Keys)
    (t : F) : Signal :=
  fun e => kernelY q k Y (t-e) - 11/2 * (if e = t then 1 else 0)

/-- Nonzero supported weights annihilating both phases and all residual columns. -/
structure Weight (q : C22ProjectiveRoot) (k : F) (E Y D : Keys)
    (w : Signal) : Prop where
  live : w ≠ 0
  support : Within E w
  first : price w (phase q k) = 0
  second : price w (fun e => phase q k (-e)) = 0
  residual : ∀ t ∈ D, price w (restCol q k Y t) = 0

theorem at_holes (q : C22ProjectiveRoot) (k : F) (w : Signal) :
    backward q k w (-1) = price w (phase q k) ∧
    backward q k w 1 = price w (fun e => phase q k (-e)) := by
  simp [backward,price]

theorem weighted_row {q : C22ProjectiveRoot} {k : F} {w B : Signal} {Y : Keys}
    {c : ℂ} (hb : Within Y B) (ht : ∀ x ∈ Y, backward q k w x = c*B x) (t : F) :
    price w (fun e => kernelY q k Y (t-e)) = c*freq q k B t := by
  have r : freq q k B t = ∑ x ∈ Y, B x * phase q k (t*x) := by
    rw [freq_sum]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    rw [show B x = 0 from Classical.byContradiction fun hn => hx (hb x hn),zero_mul]
  rw [r,Finset.mul_sum]
  unfold price kernelY
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← mul_assoc,← ht x hx,backward,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [mul_assoc,phase_mul,show -(e*x)+t*x=(t-e)*x by ring]

theorem weighted_col {q : C22ProjectiveRoot} {k : F} {w B : Signal} {Y : Keys}
    {c : ℂ} (hb : Within Y B) (ht : ∀ x ∈ Y, backward q k w x = c*B x) (t : F) :
    price w (restCol q k Y t) = c*freq q k B t - 11/2*w t := by
  rw [← weighted_row hb ht]
  unfold price restCol
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [mul_ite,mul_comm]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
