module

public import CensusStatements
public import MateNorm
public import NativeCorrelation

public section

namespace Census

open Finset
open scoped BigOperators

/-- The total energy after compression is the sum of the lags in the kernel. -/
theorem compressionEnergy {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H] (π : G →+ H) (w : G → ZMod 3) :
    (∑ r : H, foldedRow π w r * star (foldedRow π w r)) =
      ∑ s : G, if π s = 0 then TernaryMate.lag (R := ℤ) w s else 0 := by
  classical
  let term (j k : G) := integralLetter (w j) * star (integralLetter (w k))
  have expansion (r : H) : foldedRow π w r * star (foldedRow π w r) =
      ∑ j : G, ∑ k : G, if π j = r ∧ π k = r then term j k else 0 := by
    unfold foldedRow
    simp only [star_sum, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    by_cases hj : π j = r <;> by_cases hk : π k = r <;> simp [hj,hk,term]
  have collapse (j k : G) :
      (∑ r : H, if π j = r ∧ π k = r then term j k else 0) =
        if π j = π k then term j k else 0 := by
    by_cases h : π j = π k
    · simp [h]
    · have nh (r : H) : ¬ (π j = r ∧ π k = r) := fun z => h (z.1.trans z.2.symm)
      simp [nh,h]
  calc
    _ = ∑ r : H, ∑ j : G, ∑ k : G,
        if π j = r ∧ π k = r then term j k else 0 := sum_congr rfl (fun r _ => expansion r)
    _ = ∑ j : G, ∑ k : G, if π j = π k then term j k else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => collapse j k)
    _ = ∑ j : G, ∑ s : G, if π s = 0 then term j (j+s) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← Equiv.sum_comp (Equiv.addLeft j)
        (fun k => if π j = π k then term j k else 0)]
      simp [map_add]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      by_cases h : π s = 0
      · simp only [h, ite_true]
        rfl
      · simp [h]

private theorem zero_lag {G : Type*} [Fintype G] [AddCommGroup G] (w : G → ZMod 3) :
    TernaryMate.lag (R := ℤ) w 0 = Fintype.card G := by
  have unit (c : ZMod 3) :
      TernaryMate.letter (R := ℤ) c * star (TernaryMate.letter c) = 1 := by
    unfold TernaryMate.letter
    split_ifs <;> ext <;> simp [QuadraticAlgebra.star_mk]
  simp [TernaryMate.lag,unit]

/-- A pair's pooled zero-lag energy after compression depends only on the kernel size. -/
theorem pair_foldedEnergy {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H] (π : G →+ H)
    (a b : G → ZMod 3) (h : TernaryMate.IsPair a b) :
    (∑ r : H, foldedRow π a r * star (foldedRow π a r)) +
      (∑ r : H, foldedRow π b r * star (foldedRow π b r)) =
        2 * (Fintype.card G + 1 : IntegralEisenstein) -
          2 * ((Finset.univ.filter (fun s : G => π s = 0)).card : IntegralEisenstein) := by
  classical
  rw [compressionEnergy, compressionEnergy, ← sum_add_distrib]
  have each (s : G) :
      (if π s = 0 then TernaryMate.lag (R := ℤ) a s else 0) +
        (if π s = 0 then TernaryMate.lag (R := ℤ) b s else 0) =
      (if s = 0 then 2 * (Fintype.card G + 1 : IntegralEisenstein) else 0) -
        (if π s = 0 then 2 else 0) := by
    by_cases hs : s = 0
    · subst s
      simp [zero_lag]
      ring
    · by_cases hk : π s = 0 <;> simp [hs,hk,h s hs]
  simp_rw [each]
  rw [sum_sub_distrib]
  simp [Finset.sum_ite, mul_comm]

theorem nativeEightEnergy (a b : Word 56) (h : Pair a b) : eightEnergy a b = 100 := by
  let π : ZMod 56 →+ ZMod 8 := (ZMod.castHom (dvd_mul_right 8 7) (ZMod 8)).toAddMonoidHom
  have hk : (Finset.univ.filter (fun s : ZMod 56 => π s = 0)).card = 7 := by decide
  have e := pair_foldedEnergy π a b ((TernaryMate.native_iff a b).mpr h)
  change eightEnergy a b = _ at e
  rw [hk,ZMod.card] at e
  convert e using 1
  norm_num

/-- The four modulo-four survivors in the real sector have only 52 units of energy. -/
theorem realEightEnergy : ∀ q ∈ realResidues,
    eightEnergy (digits (n := 56) q.1) (digits q.2) = 52 := by decide +kernel

end Census
