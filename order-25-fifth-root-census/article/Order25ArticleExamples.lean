module

public import Order25ArticleAnswer
public import Order25PrintedWitnesses
import Order25FifthProfileNormal
import Order25PrintedUnitGainNormalizationControls
import Order25PrintedRowKernelFourierControls
import Order25PrintedBerezinTransportSolution
import Order25PrintedPlainSpectrumControls
import Order25PrintedPlainSpectralPageSolution
import Order25PrintedPlainOffFourierBoundSolution
import Order25PrintedWeightedPassageControl

/-! Closed instances of the public statements on labelled order-25 arrays.
The underlying catalogue uses ordinary equivalence unless transpose is explicit. -/

public section
noncomputable section
namespace Order25Comparator.Probes

open LegendrePairs.Order25.FifthCensus
open ProfileData (panel plain pull page)
open PrintedWitnesses (tilt spike actor)
open SixTables (member)
open GapData (witness mate defect angular signed domain)

/-- A nonsymmetric source gets a symmetric representative in its ordinary class. -/
theorem symmetricInClass :
    panel plain tilt (1,0) (0,0) ≠ panel plain tilt (0,0) (1,0) ∧
    stationary (panel plain tilt) ∧
    ∃ K : Square, eligible K ∧ ordinary (panel plain tilt) K ∧
      (∀ i j : Axis, K i j = K j i) := by
  obtain ⟨unequal,fixed,_⟩ := PrintedWitnesses.same_class
  obtain ⟨_,_,_,_,_,_,_,realize⟩ := Order25Comparator.translationCensus
  exact ⟨unequal,fixed,realize (panel plain tilt) fixed⟩

/-- Both translations occur on a labelled nonsymmetric board with one phase spike. -/
theorem bothArms :
    panel plain spike (1,0) (2,0) ≠ panel plain spike (2,0) (1,0) ∧
    translates (panel plain spike) ∧ translates (turn (panel plain spike)) ∧
    ∃ D : ProfileData.Offsets, ordinary (panel plain spike) (panel plain D) := by
  obtain ⟨unequal,r,c,_⟩ := PrintedWitnesses.arms
  have b := (ProfileData.all_panels plain spike).1
  exact ⟨unequal,r,c,(Order25Comparator.normalForms (panel plain spike) b).2.mp ⟨r,c⟩⟩

/-- Fix the actual source offset before finding the target offset in a moved chart. -/
theorem movedChart :
    (pull actor plain 0) 0 ≠ (plain 0) 0 ∧ page plain 0 ≠ page plain spike ∧
    ∃ E, ordinary (panel plain spike) (panel (pull actor plain) E) := by
  have same : ProfileData.sameProfile plain (pull actor plain) := by
    refine ⟨actor,fun _ => 1,fun _ => 0,fun _ => (show (1 : GapData.F) ≠ 0 by decide),?_⟩
    intro k s
    rw [one_mul,add_zero]
  obtain ⟨moved,_,_,different,_⟩ := PrintedWitnesses.fixed_offset
  exact ⟨moved,different,
    (Order25Comparator.profileOrbits.1 plain (pull actor plain) spike).mp same⟩

/-- Four literal winner labels; the last two merge only when transpose is allowed. -/
theorem crossedMembers :
    member 1 (1,0) (1,0) = 1 ∧ member 2 (1,0) (1,0) = 2 ∧
    member 3 (1,0) (2,0) = 4 ∧ member 4 (1,0) (2,0) = 3 ∧
    Spectra.spectral (member 3) ∧ Spectra.spectral (member 4) ∧
    ¬ GapData.ordinaryEquiv (member 3) (member 4) ∧ Spectra.join (member 3) (member 4) := by
  obtain ⟨_,_,s,_,_,_,_,_,_,relation⟩ := Order25Comparator.fourierClasses
  have k := relation 3 4
  exact ⟨by decide,by decide,by decide,by decide,(s 3).1,(s 4).1,
    fun h => (show (3 : Fin 6) ≠ 4 by decide) (k.1.mp h),k.2.mpr (by decide)⟩

/-- One pair, the same multiplier on both matrices, and two distinct rational defects. -/
theorem markedPair :
    domain witness ∧ domain mate ∧ GapData.locus witness ∧
    defect ℚ witness = 16 ∧ defect ℚ mate = 40 ∧ signed mate = 24 ∧
    (∀ w : GapData.Fˣ, (angular witness w).charpoly = (angular mate w).charpoly) := by
  obtain ⟨_,hw,hm,s,_,rm,qw,qm,spec,att,_⟩ := Order25Comparator.offFourierMaximum
  have gap : signed mate = 24 :=
    (congrArg₂ (fun x y : ℕ => (x : ℤ) - (y : ℤ)) rm qm).trans (by decide)
  exact ⟨hw,hm,(att witness hw).mp s,qw,qm,gap,spec⟩

open ProjectiveRows (standardFourierSquare OriginalRowKernel ReadsOriginal)
open LegendrePairs.Order25.Lines (A Fourier)
open GapPair.Projected.FourierRigidity (printedProfile)
open GapPair.Projected.FourierRigidity.Roster (OrbitWord)
open GapData (F Site PhaseTable phase isButson fourier)
open ProfileData (Actor key stabilizes fixedPages fixedRawExponent fixedCycleExponent)
open ProfileData (PhysicalPhaseBoard physicalFourStrips OriginalOrdinaryFibre)

/-- Two negative gains are individually not fifth roots. A common scalar fixes both. -/
theorem oppositeGains :
    (-1 : ℂ) ^ 5 ≠ 1 ∧
    ∃ z : ℂ, z ≠ 0 ∧ ((-1 : ℂ) * z) ^ 5 = 1 ∧ ((-1 : ℂ) / z) ^ 5 = 1 := by
  obtain ⟨hb,u,e,bad,_⟩ := printedUnitGainNormalization_fourier
  obtain ⟨_,z,hz,r,c,_⟩ :=
    (Order25Comparator.unitGainNormalization standardFourierSquare standardFourierSquare
      (Equiv.refl Axis) (Equiv.refl Axis) hb hb).1 (fun _ => -1) (fun _ => -1) u u e
  exact ⟨bad,z,hz,r (0,0),c (0,0)⟩

/-- Apply the order-25 implication to the actual labelled Fourier rows. -/
theorem fullProjectiveKernel :
    butson standardFourierSquare ∧ ReadsOriginal standardFourierSquare (A Fourier) ∧
    Nat.card (OriginalRowKernel (A Fourier)) = 25 ∧
    ordinary standardFourierSquare standardFourierSquare := by
  obtain ⟨hb,read,card,_⟩ := ProjectiveRows.originalRowKernelFourier_instance
  have h := Order25Comparator.largeRowKernel.2 standardFourierSquare hb (A Fourier) read
  exact ⟨hb,read,card,(h.2.2.1 card).1⟩

/-- A nonidentity affine translation of the fibre key fixes the plain profile. -/
theorem keyTranslation :
    ∃ g : Actor, key g 0 = 1 ∧ stabilizes plain g ∧
      fixedRawExponent plain g = fixedCycleExponent plain g ∧
      Nat.card ↥(fixedPages plain g) = 5 ^ fixedCycleExponent plain g := by
  let g : Actor := (Equiv.refl F,⟨1,(by decide)⟩,1)
  have stable : stabilizes plain g := by
    refine ⟨fun _ => 1,fun _ => 0,fun _ => (show (1 : F) ≠ 0 by decide),?_⟩
    intro k s
    simp [pull,plain,g]
  have c := (Order25Comparator.fixedFibre plain (fun _ => ⟨rfl,rfl⟩)).1 g stable
  exact ⟨g,by simp [key,g],stable,c.2.2.1,c.2.2.2⟩

/-- The first two normalized profile orbits have different cardinalities. -/
theorem orbitSizes :
    Nat.card (OrbitWord 0) = 6 ∧ Nat.card (OrbitWord 1) = 150 :=
  ⟨Order25Comparator.profileOrbitSizes.1 0,Order25Comparator.profileOrbitSizes.1 1⟩

/-- One fewer quotient coordinate survives in the second profile. -/
theorem twoDimensions :
    Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile 0)) = 9 ∧
    Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (printedProfile 1)) = 8 :=
  ⟨Order25Comparator.phaseDimensions 0,Order25Comparator.phaseDimensions 1⟩

/-- Distinguish the two adjacent ordinary-count rows interchanged by the test. -/
theorem orderedCounts :
    Nat.card (OriginalOrdinaryFibre (printedProfile 4)) = 39375 ∧
    Nat.card (OriginalOrdinaryFibre (printedProfile 5)) = 20375 :=
  ⟨Order25Comparator.ordinaryClassCounts 4,Order25Comparator.ordinaryClassCounts 5⟩

/-- The two named zero offsets attain different marked real defects. -/
theorem distinctCeilings :
    defect ℝ (A ⟨printedProfile 1,fun _ _ => 0⟩) = 64 ∧
    defect ℝ (A ⟨printedProfile 7,fun _ _ => 0⟩) = 28 :=
  ⟨(Order25Comparator.profileMaxima 1).2.1,(Order25Comparator.profileMaxima 7).2.1⟩

open ProfileData.OneSided (kernelOrders printedOneSidedWord)

/-- Transpose reverses the one-sided pair of projective kernel orders. -/
theorem twoOrientations :
    kernelOrders printedOneSidedWord = (5,1) ∧
    kernelOrders (fun i j => printedOneSidedWord j i) = (1,5) :=
  Order25Comparator.oneSided.2

open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
  (Aff crossedType printedCrossedPhysicalClaim)

/-- Translation by one on the physical quotient, with all four labels of its type. -/
theorem translationPage :
    (∃ U : Submodule (ZMod 5) (ProfileData.PhysicalPhaseBoard ⧸
        ProfileData.physicalFourStrips plain),
      (∀ X : ProfileData.PhysicalPhaseBoard, (ProfileData.physicalFourStrips plain).mkQ X ∈ U ↔
        (ProfileData.physicalFourStrips plain).mkQ X =
          (ProfileData.physicalFourStrips plain).mkQ (fun i => X (i.2,i.1+1))) ∧
      Module.finrank (ZMod 5) U = 2) ∧
    (Finset.univ.filter (fun c : Aff => crossedType c = 1)).card = 4 := by
  let c : Aff := (⟨1,(by decide)⟩,1)
  have t : crossedType c = 1 := (show crossedType (⟨1,(by decide)⟩,1) = 1 by decide)
  refine ⟨?_,Order25Comparator.physicalCrossed.1.2 1⟩
  have crossed : printedCrossedPhysicalClaim := Order25Comparator.physicalCrossed
  obtain ⟨_,_,_,fixed⟩ := crossed.2.2
  obtain ⟨U,hU,dU⟩ := fixed c
  rw [t] at dU
  refine ⟨U,?_,dU⟩
  intro X
  simpa only [c,one_mul] using hU X

open GapData (orderedBerezinDimension weightedVelocityFourier)
open Matrix

/-- The primary and simultaneous fixed dimensions are already unequal on the mate. -/
theorem differentFixedSpaces :
    isButson mate ∧ orderedBerezinDimension ℝ mate = 113 ∧
      orderedBerezinDimension ℚ mate = 89 := by
  obtain ⟨hb,r,q⟩ := GapData.printedBerezinTransport_mate
  have t := Order25Comparator.berezinTransport mate hb
  exact ⟨hb,t.2.1.trans r,t.2.2.trans q⟩

section
open scoped Classical ComplexConjugate Matrix
open GapData (PrimaryCycleSites primaryFrequencyStep primaryFrequencyGain primaryCycleCharge)
open ProfileData (Directions sameProfile)

/-- Clock two sends (0,1,0,1) to (3,1,2,1) with exponent two.
A charged cycle loses a direction. The zero-offset row at profile one has
113 full and 64 marked directions. The last test uses the unitary identity. -/
theorem mixedClock :
    (∃ (w : Fˣ) (D : PhaseTable) (V : Matrix Site Site ℂ),
      (w : F) = 2 ∧ ((w⁻¹ : Fˣ) : F) = 3 ∧
      (∀ p : Site, D p = p.1 * p.2) ∧
      (∀ i j : Site, V i j = if i = (3,1) ∧ j = (2,1) then 1 else 0) ∧
      weightedVelocityFourier (Matrix.of fun i j =>
        (angular (A ⟨plain,fun k s => D (s,k)⟩) w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i,j))
        0 1 0 1 = phase 2 * weightedVelocityFourier V 3 1 2 1) ∧
    (∃ (π : Directions) (p : Equiv.Perm GapData.Grid) (D : PhaseTable) (z : GapData.Grid),
      (∀ i, p i = primaryFrequencyStep π i) ∧
      Nat.card (PrimaryCycleSites p z) = 5 ∧ primaryCycleCharge p π D z = 1 ∧
      primaryFrequencyGain π D (p.symm z) = 1 ∧
      defect ℝ (A ⟨π,fun k s => D (s,k)⟩) < defect ℝ (A ⟨π,fun _ _ => 0⟩) ∧
      defect ℝ (A ⟨π,fun k s => D (s,k)⟩) + 49 =
        (Finset.univ.filter fun c : Quotient (Equiv.Perm.SameCycle.setoid p) =>
          primaryCycleCharge p π D c.out = 0).card) ∧
    (∃ q : Equiv.Perm GapData.Grid,
      (∀ z, q z = primaryFrequencyStep (printedProfile 1) z) ∧
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid q)) = 113 ∧
      ¬ sameProfile plain (printedProfile 1) ∧
      let B := A ⟨printedProfile 1,fun _ _ => 0⟩
      isButson B ∧ defect ℝ B = 64 ∧ signed B < 80 ∧ defect ℝ (GapData.transposed B) = 64) ∧
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ V : Fin 2 → Fin 2 → ℂ,
        (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
          (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · let w : Fˣ := ⟨2,3,by decide,by decide⟩
    let D : PhaseTable := fun p => p.1 * p.2
    let V : Matrix Site Site ℂ := Matrix.of fun i j =>
      if i = (3,1) ∧ j = (2,1) then 1 else 0
    refine ⟨w,D,V,rfl,rfl,fun _ => rfl,fun _ _ => rfl,?_⟩
    let j := (0 : F) + (w : F)*1
    let r := (plain 0).symm (plain 0 0 - (w : F)*1)
    let d := ((w⁻¹ : Fˣ) : F)*(plain j 0 - plain j r)
    let e := ((w⁻¹ : Fˣ) : F)*(D (0,j) - D (r,j) + D (r,0) - D (0,0))
    have hj : j = 2 := (show (0 : F) + 2 * 1 = 2 by decide)
    have hr : r = 3 := (show (0 : F) - 2 * 1 = 3 by decide)
    have hd : d = 1 := by
      change (3 : F) * (0 - r) = 1
      rw [hr]; decide
    have he : e = 2 := by
      change (3 : F) * (0*j - r*j + r*0 - 0*0) = 2
      rw [hr,hj]; decide
    exact (Order25Comparator.weightedPassage.1.1 w plain D V 0 1 0 1).trans
      (show phase e * weightedVelocityFourier V r d j 1 =
        phase 2 * weightedVelocityFourier V 3 1 2 1 by rw [he,hr,hd,hj])
  · obtain ⟨π,p,D,z,hp,hn,hc,hg,hd,_⟩ := GapData.printedWeightedPassage_literals.1
    obtain ⟨q,hq,_,counts⟩ := Order25Comparator.weightedPassage.2.2.2.1 π
    have e : q = p := Equiv.ext fun i => (hq i).trans (hp i).symm
    subst q
    exact ⟨π,p,D,z,hp,hn,hc,hg,hd,(counts D).2⟩
  · obtain ⟨q,hq,_,hn,hrow⟩ := GapData.printedWeightedPassage_literals.2.1
    obtain ⟨hb,_,hg,_⟩ := hrow
    obtain ⟨p,hp,sz⟩ := Order25Comparator.weightedPassage.2.2.2.2.1 (1 : Fin 10)
    have e : p = q := Equiv.ext fun i => (hp i).trans (hq i).symm
    subst p
    let B := A ⟨printedProfile 1,fun _ _ => 0⟩
    have hr : defect ℝ B = 64 := (Order25Comparator.weightedPassage.2.2.1 (1 : Fin 10)).2.1
    have ht := (Order25Comparator.weightedPassage.2.2.2.2.2.2.1 B hb).2.1
    exact ⟨q,hq,sz,hn,hb,hr,hg,ht.symm.trans hr⟩
  · obtain ⟨U,hl,hr,_⟩ := GapData.printedWeightedPassage_literals.2.2
    exact ⟨U,hl,hr,Order25Comparator.weightedPassage.2.2.2.2.2.2.2 (Fin 2) U hl hr⟩
end

open Spectra.PlainSpectrum (printedSparseOffset)
open Spectra.TableABC (PrintedMemberPageOrbit)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)

/-- On the column cubic, the page has exactly one sparse coefficient triple. -/
theorem columnCubic :
    (angular (ProfileData.entry plain (printedSparseOffset (0,0,1))) 1).charpoly = fourier ∧
    ∃! p : F × F × F, page plain (printedSparseOffset p) =
      page plain (printedSparseOffset (0,0,1)) := by
  have h := Spectra.PlainSpectrum.printedPlainSpectrum_instance.1
  exact ⟨h,(Order25Comparator.plainSpectrum (printedSparseOffset (0,0,1))).mp h⟩

/-- The row cubic and the sum of the two cubics have different orbit sizes. -/
theorem twoCubicOrbits :
    Nat.card (PrintedMemberPageOrbit 3) = 20 ∧ Nat.card (PrintedMemberPageOrbit 5) = 80 :=
  ⟨Order25Comparator.tableOrbitSizes 3,Order25Comparator.tableOrbitSizes 5⟩

/-- Compare the Fourier row kernel to the final representative’s column kernel. -/
theorem kernelContrast :
    Nat.card {q : ProjectiveWord // Moves (member 0) q} = 25 ∧
    Nat.card {q : ProjectiveWord // Moves (fun i j => member 5 j i) q} = 5 :=
  ⟨(Order25Comparator.tableKernelSizes 0).1,(Order25Comparator.tableKernelSizes 5).2⟩

/-- Equal real defects in the first and final rows of the second table. -/
theorem firstLastReal :
    defect ℝ (member 0) = 96 ∧ defect ℝ (member 5) = 96 :=
  ⟨Order25Comparator.tableRealDefects 0,Order25Comparator.tableRealDefects 5⟩

/-- The same two rational defects are different; the middle row separates both. -/
theorem threeRationalValues :
    defect ℚ (member 0) = 96 ∧ defect ℚ (member 3) = 16 ∧ defect ℚ (member 5) = 20 :=
  ⟨Order25Comparator.tableRationalDefects 0,Order25Comparator.tableRationalDefects 3,
    Order25Comparator.tableRationalDefects 5⟩

open GapData (PrintedPlainSpectralPage printedPlainBoundBoard printedExceptionalPolynomial)

/-- The zero phase page is in the 125, not omitted before counting. -/
theorem zeroInCount :
    Nat.card PrintedPlainSpectralPage = 125 ∧
    ∃ q : PrintedPlainSpectralPage, q.val = page plain (fun _ _ => 0) :=
  ⟨Order25Comparator.plainPageCount,GapData.printedPlainSpectralPageLiteral.2⟩

/-- Apply the rational floor on a row chart with a nonzero mixed term. -/
theorem nonzeroOffset :
    ∃ D : PhaseTable, D (1,1) = 1 ∧ D (0,1) = 0 ∧
      16 ≤ defect ℚ (ProfileData.entry plain (fun s k => D (s,k))) := by
  let D : PhaseTable := fun p => p.1^2 * p.2^3
  exact ⟨D,(show (1 : F)^2 * 1^3 = 1 by decide),(show (0 : F)^2 * 1^3 = 0 by decide),
    Order25Comparator.rationalFloor plain D⟩

/-- The quartic product satisfies the required primary exclusion. -/
theorem quarticBound :
    ∃ D : PhaseTable, (∀ p : Site, D p = p.1^4 * p.2^4) ∧
      (angular (printedPlainBoundBoard D) 1).charpoly ≠ fourier ∧
      defect ℝ (printedPlainBoundBoard D) ≤ 56 ∧ signed (printedPlainBoundBoard D) ≤ 40 := by
  let D : PhaseTable := fun p => p.1^4 * p.2^4
  have h := GapData.printedPlainOffFourierBoundLiteral.1
  exact ⟨D,fun _ => rfl,h,Order25Comparator.plainOffFourierBounds D h⟩

/-- Evaluate both physical polynomials at the same non-self-inverse multiplier. -/
theorem matchedSecondClock :
    ∃ w : Fˣ, (w : F) = 2 ∧ ((w⁻¹ : Fˣ) : F) = 3 ∧
      (angular witness w).charpoly = printedExceptionalPolynomial ∧
      (angular mate w).charpoly = printedExceptionalPolynomial := by
  let w : Fˣ := ⟨2,3,by decide,by decide⟩
  exact ⟨w,rfl,rfl,Order25Comparator.exceptionalSpectrum w⟩

end Order25Comparator.Probes
end
