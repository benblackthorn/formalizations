module

public import BHGeometricProofs
public import BHPrimeProofs
public import BHCatalogueListSolution
public import BHMainExceptionalPhase

/-! Small instances of the order, level and prime-field calculations. -/

public section

namespace BHExamples.Branches

open BHMinimality (family EqualRanks primeMatrix)
open BHPrintedPair.P8 (base positive atFirst)
open BHMain.Exceptional (fourier)
open BHT11Levels (attainable)
open Butson.Secant
open scoped ComplexConjugate

/-- Use two different rows at the fourth-root member of the order-four family. -/
theorem fourth_root :
    EqualRanks (family Complex.I) ∧
    ∃ (a : ℂ) (L M : Fin 4 → ℚ), a ≠ 0 ∧ ∀ j,
      family Complex.I 1 j * conj (family Complex.I 0 j) =
        a * ((L j : ℂ) + Complex.I * (M j : ℂ)) := by
  have unit : Complex.I * conj Complex.I = 1 := by simp [Complex.I_mul_I]
  exact ⟨BHGeometry.level_verified.2.1 Complex.I unit,
    BHGeometry.level_verified.1 Complex.I unit 1 0 (by decide)⟩

/-- Different marked axes at two, and a vanishing sum with both signs. -/
theorem prime_two :
    BHMainRelative.cut Complex.ofRealHom (primeMatrix 2) 0 1 = 0 ∧
    BHMainRelative.cut (Rat.castHom ℂ) (primeMatrix 2) 0 1 = 0 ∧
    2 ∣ Fintype.card (Fin 2) := by
  obtain ⟨R, Q⟩ := BHGeometry.level_verified.2.2.1 2 0 1
  exact ⟨R, Q, BHGeometry.level_verified.2.2.2.1 2 (![1,-1] : Fin 2 → ℂ)
    (by intro i; fin_cases i <;> simp) (by simp [Fin.sum_univ_two])⟩

/-- At order six, the Fourier matrix attains a level strictly below eight. -/
theorem fourier_six :
    let A := fourier 6 (positive 6)
    5 ∉ attainable A ∧ 7 ∉ attainable A ∧ EqualRanks A := by
  have z : IsPrimitiveRoot (positive 6) 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  have six : 6 ∈ attainable (fourier 6 (positive 6)) := by
    refine ⟨by decide, fun _ => 1, fun _ => 1, by simp, by simp, ?_⟩
    intro i j
    simpa [fourier] using BHMain.Exceptional.phase_power z (i * j)
  obtain ⟨a, b, levels⟩ := BHGeometry.level_verified.2.2.2.2.1 _
    (BHMain.Exceptional.fourier_hadamard z) (ZMod.card 6)
  exact ⟨a, b, levels 6 six (by decide)⟩

open BHStraight (generator speed motion)

/-- The generator moves the (2,3) entry and its real velocity integrates on (0,1). -/
theorem straight_generator :
    generator 2 3 = 1 ∧ generator ∈ atFirst (Rat.castHom ℂ) base 0 ∧
    (∑ j ∈ Finset.univ.filter (fun j => speed 2 j - speed 0 j = 1),
      base 2 j * conj (base 0 j)) = 0 ∧
    (∀ t : ℝ, 0 < t → t < 1 → BHT11Amplify.hadamard (motion speed t)) ∧
    ∃! c : ℝ, speed = c • speed := by
  have straight := BHGeometry.tangent_verified.2.2
  have rational := (straight.2.1 generator).mpr ⟨1, (one_smul _ _).symm⟩
  have axes := (straight.2.2.2.2 speed).mpr ⟨1, (one_smul _ _).symm⟩
  have path (t : ℝ) (_ : 0 < t) (_ : t < 1) : BHT11Amplify.hadamard (motion speed t) := by
    simpa only [one_smul] using straight.2.2.2.1 1 t
  obtain ⟨c, hc⟩ := (straight.2.2.2.2 speed).mp ⟨axes.1, axes.2.1, 0, 1, zero_lt_one, path⟩
  refine ⟨straight.1, rational, straight.2.2.1 2 0 (by decide) 1, path, c, hc, ?_⟩
  intro d hd
  have cell := congrArg (fun X : Matrix (Fin 6) (Fin 6) ℝ => X 2 3) (hd.symm.trans hc)
  simpa [speed, straight.1] using cell

attribute [local instance] Butson.Secant.sevenPrime

/-- Choose a generator at seven and a nonzero cyclic shift, and one Walsh factor at five. -/
theorem border_and_walsh :
    (∃ g : (ZMod 7)ˣ, orderOf g = 6 ∧
      BHInversionBorder.correlation (BHInversionBorder.sequence g) 1 = -1) ∧
    BHT11Amplify.gap (BHT11Amplify.product (BHT10Inversion.seed 5)
      (BHInversionWalsh.walsh 1)) ≥ 10 := by
  have border := BHPrime.borders_verified.1 7 (by decide)
  obtain ⟨g, hg⟩ := border.2.2.2.1
  have pair := border.2.2.2.2 g hg
  exact ⟨⟨g, hg, (pair.2.2.2.2.2.1 1 (by decide)).2.1⟩,
    (BHPrime.borders_verified.2.2.2.2.2 1).2.2.2.2.2⟩

/-- Inversion away from zero, and the exceptional, midpoint and ordinary swap centres. -/
theorem centres_seven :
    let π := Equiv.swap (0 : ZMod 7) 1
    b (Equiv.inv (ZMod 7)) 1 = 3 ∧ b π 0 = 3 ∧ b π 4 = 7 ∧ b π 2 = 5 ∧
    (∑ c, b π c) = 33 ∧
    (Butson.SheetMeasure.CurveRows.defects (matrix π) (0, 0)).1 = 192 := by
  obtain ⟨inv, swap, totals, marked⟩ := BHPrime.examples_verified
  have counts := swap 7 (by decide)
  exact ⟨((inv 7 (by decide)).2.2 1 (by decide)).1, (counts.1 0 (Or.inl rfl)).1,
    ((counts.2 4 (by decide) (by decide)).2.1 (by decide)).2,
    ((counts.2 2 (by decide) (by decide)).2.2.1 (by decide)).2,
    (totals 7 (by decide)).1, congrArg Prod.fst (marked 7 (by decide)).2⟩

/-- A positive divisor argument and the gap comparison at the printed three-cycle. -/
theorem bounds_seven :
    BHT10Inversion.gamma 6 ≤ 6 * (Nat.divisors 6).card ∧
    gap sevenExample ≤ maximumGap 7 ∧ maximumGap 7 ≤ 210 := by
  obtain ⟨each, bound⟩ := BHPrime.estimates_verified.2.1 7 ⟨3, rfl⟩
  exact ⟨(BHPrime.estimates_verified.1.1 6).1, (each sevenExample).2, bound⟩

open BHCatalogue (catalogue Valid)

/-- Catalogue entry 23 has a strict gap, so the level-eight implication applies. -/
theorem strict_table :
    let a := catalogue[22]'(by rw [BHCatalogue.catalogue_answer.1]; decide)
    Valid a ∧ a.level = 8 := by
  have inside : 22 < catalogue.length := by rw [BHCatalogue.catalogue_answer.1]; decide
  have valid := BHCatalogue.catalogue_answer.2.1 _ (List.getElem_mem inside)
  exact ⟨valid, valid.2.2.2.2.2.2.2.2.2 (by change 7 < 8; decide)⟩

end BHExamples.Branches
