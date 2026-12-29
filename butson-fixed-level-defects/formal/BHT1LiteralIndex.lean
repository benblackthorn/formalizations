module

public import BHT1LiteralGroup
public import BHT1LiteralRanksR2
public import BHT1LiteralTower
public import BHP3OrderedCells
public import BHLinearDephase
public import BHC5BalanceTensor
public import BHT1PairedIndex
public import BHT1FamilyGauge

import BHT1FixedOnes
import BHT1GaugeCut

public section

/- The dimension at every power is computed on the literal real or
   rational arrays. Haar data live on the two specified closures.
   This is the index and equality part, not the local Gaussian rate. -/
namespace Butson.TensorScale.Literal

open Filter MeasureTheory
open scoped Topology
open Butson.SheetMeasure
open Butson.LinearDephase (anchored)
open BHP3Rect.Numbered (rows)
open Physical (Balanced balanced_tensor)
open Moments (tensor)

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Tensor defect with the row and column at the chosen word fixed. -/
@[expose] noncomputable def primed (σ : K →+* ℂ) (H : Matrix I I ℂ)
    (a : ∀ r : ℕ, Fin r → I) (r : ℕ) : ℝ :=
  (Module.finrank K ↥(rows σ (tensor r H) ⊓ anchored K (a r)) : ℝ)

theorem cut_read (σ : K →+* ℂ) {H : Matrix I I ℂ} (h : Balanced H)
    (a : ∀ r : ℕ, Fin r → I) :
    primed σ H a = cut (Fintype.card I) (full σ H) := by
  funext r
  have eq := GaugeCut.remove (balanced_tensor h r) σ (a r)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at eq
  exact eq

theorem paired_cut (σ : K →+* ℂ) {H : Matrix I I ℂ} (h : Balanced H)
    (a : ∀ r : ℕ, Fin r → I × I) :
    primed σ (pair H) a = cut (Fintype.card I ^ 2) (full σ (pair H)) := by
  rw [cut_read σ (pair_balanced h),Fintype.card_prod,pow_two]

variable [Nonempty I] {q : ℕ} [NeZero q] {ξ : ℂ}
  (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
  (h : Balanced H)
  [CompactSpace (joint H hz ht h)] [SecondCountableTopology (joint H hz ht h)]
  [MeasurableSpace (joint H hz ht h)] [BorelSpace (joint H hz ht h)]
  [MeasurableMul (joint H hz ht h)]
  [CompactSpace (cyclic H hz ht h)] [BorelSpace (cyclic H hz ht h)]
  [MeasurableMul (cyclic H hz ht h)]
  (μC : Measure (cyclic H hz ht h))
  [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
  (μG : Measure (joint H hz ht h))
  [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]

include μC μG in
theorem paired_index (hn : 2 ≤ Fintype.card I) (a : ∀ r : ℕ, Fin r → I × I) :
    let C := cyclic H hz ht h
    let X := full Complex.ofRealHom (pair H)
    let Y := full (Rat.castHom ℂ) (pair H)
    let X' := primed Complex.ofRealHom (pair H) a
    let Y' := primed (Rat.castHom ℂ) (pair H) a
    (∀ r, 0 < X r) ∧ (∀ᶠ r in atTop, 0 < X' r) ∧
    Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
    Tendsto (fun r => Y' r / X' r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
    ((∀ r : ℕ, 0 < r → X r = Y r) ↔ C = ⊤) ∧
    ((∀ r : ℕ, 0 < r → X' r = Y' r) ↔ C = ⊤) := by
  let C := cyclic H hz ht h
  have card : Fintype.card (I × I) = Fintype.card I ^ 2 := by
    rw [Fintype.card_prod,pow_two]
  obtain ⟨x,y⟩ := paired_ranks H hz ht h
  have law : Index.IndexLaw C (Fintype.card I ^ 2)
      (full Complex.ofRealHom (pair H)) (full (Rat.castHom ℂ) (pair H)) := by
    rw [x,y]
    exact Index.paired_index C μC μG (action H hz ht h) (action_continuous H hz ht h)
      hn card (action_unitary H hz ht h) (fixed_vector H hz ht h) (action_faithful H hz ht h)
  simp only [paired_cut Complex.ofRealHom h a,paired_cut (Rat.castHom ℂ) h a]
  exact ⟨law.live,law.anchored,law.full,law.dephased,law.identical,Index.anchored_identical C law⟩

end Butson.TensorScale.Literal
