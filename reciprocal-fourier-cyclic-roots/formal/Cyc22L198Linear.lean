module

import Cyc22EraseParallel
public import Cyc22L198Forms
public import Cyc22EraseDegreePriceInterface

public section

open Cyc22.LengthInterface.Erasure.Moving renaming probe → unitVector

/- The literal positive Fourier matrix, and the two annihilator
   directions for the original range subspace. -/
namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface.Nonresonant (embed V)
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
  (off)
noncomputable section

theorem entry (x : Vec) (m : Mark) :
    embed zeta x m = ∑ i : G, coefficient m i * x i := by
  cases m with
  | inl a =>
    change x a = ∑ i : G, coefficient (.inl a) i * x i
    simp [coefficient, ite_mul]
  | inr j => rfl

private theorem unit_entry (i : G) (m : Mark) :
    embed zeta (unitVector i) m = coefficient m i := by
  rw [entry]
  simp [unitVector, mul_ite]

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Evaluation of a marked form over a complex algebra. -/
@[expose] def value (x : G → R) (m : Mark) : R :=
  ∑ i : G, algebraMap ℂ R (coefficient m i) * x i

/-- Coordinate of the linear dependence sum over the complex algebra. -/
@[expose] def gradient (d : Mark → R) (i : G) : R :=
  ∑ m : Mark, algebraMap ℂ R (coefficient m i) * d m

theorem time_value (x : G → R) (i : G) : value x (.inl i) = x i := by
  unfold value
  rw [Finset.sum_eq_single i]
  · simp [coefficient]
  · intro j _ hji
    simp [coefficient, Ne.symm hji]
  · simp

theorem off_value (x : G → R) (c : Mark → ℂ) (hc : off (V zeta) c) :
    (∑ m : Mark, algebraMap ℂ R (c m) * value x m) = 0 := by
  have orth (i : G) : (∑ m : Mark, c m * coefficient m i) = 0 := by
    have t := hc ⟨embed zeta (unitVector i), ⟨unitVector i, rfl⟩⟩
    change (∑ m : Mark, c m * embed zeta (unitVector i) m) = 0 at t
    simpa only [unit_entry] using t
  simp only [value, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul, ← map_sum, orth, map_zero, zero_mul]

theorem gradient_iff (d : Mark → R) :
    (∀ i : G, gradient d i = 0) ↔
    ∀ v : V zeta, (∑ m : Mark, algebraMap ℂ R (v.val m) * d m) = 0 := by
  constructor
  · intro hyp v
    obtain ⟨x, hx⟩ := v.property
    rw [← hx]
    simp only [entry, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = algebraMap ℂ R (x i) * gradient d i := by
        rw [gradient, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_comm _ (algebraMap ℂ R (x i)), mul_assoc]
      _ = 0 := by rw [hyp, mul_zero]
  intro hyp i
  have t := hyp ⟨embed zeta (unitVector i), ⟨unitVector i, rfl⟩⟩
  change (∑ m : Mark, algebraMap ℂ R
    (embed zeta (unitVector i) m) * d m) = 0 at t
  simpa only [unit_entry, gradient] using t

private def rowTest (m l : Mark) : ℂ :=
  (if l = m then 1 else 0) -
    ∑ i : G, if l = .inl i then coefficient m i else 0

private theorem test_value (u : Mark → R) (m : Mark) :
    (∑ l : Mark, algebraMap ℂ R (rowTest m l) * u l) =
      u m - value (fun i => u (.inl i)) m := by
  have extract (n : Mark) (a : ℂ) :
      (∑ l : Mark, algebraMap ℂ R (if l = n then a else 0) * u l) =
        algebraMap ℂ R a * u n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro l _ h
      simp [h]
    · simp
  simp only [rowTest, map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [extract, map_one, one_mul, Finset.sum_comm]
  simp only [extract, value]

private theorem test_off (m : Mark) : off (V zeta) (rowTest m) := by
  intro v
  obtain ⟨x, hx⟩ := v.property
  rw [← hx]
  change (∑ l : Mark, algebraMap ℂ ℂ (rowTest m l) * embed zeta x l) = 0
  rw [test_value]
  change embed zeta x m - (∑ i : G, coefficient m i * x i) = 0
  exact sub_eq_zero.mpr (entry x m)

theorem recover (u : Mark → R)
    (rows : ∀ c : Mark → ℂ, off (V zeta) c →
      (∑ m : Mark, algebraMap ℂ R (c m) * u m) = 0) (m : Mark) :
    value (fun i => u (.inl i)) m = u m := by
  have t := rows (rowTest m) (test_off m)
  rw [test_value] at t
  exact (sub_eq_zero.mp t).symm

end
end RF.CyclicRootRoles.At22.CompareAtlas
