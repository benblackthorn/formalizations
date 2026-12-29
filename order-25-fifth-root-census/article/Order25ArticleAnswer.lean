module

public import Order25FifthIntersectionStatement
public import Order25FifthProfileStatement
public import Order25SpectrumStatement
public import Order25GapPairLiteralStatement
public import Order25PrintedBerezinTransportStatement
public import Order25PrintedCrossedPhysicalStatement
public import Order25PrintedExceptionalSpectrumStatement
public import Order25PrintedFixedFibreStatement
public import Order25PrintedOneSidedStatement
public import Order25PrintedOrdinaryStatement
public import Order25PrintedPhaseStatement
public import Order25PrintedPlainOffFourierBoundStatement
public import Order25PrintedPlainSpectralPageStatement
public import Order25PrintedPlainSpectrumStatement
public import Order25PrintedProfileOrbitStatement
public import Order25PrintedRealMaxStatement
public import Order25PrintedRowKernelFourierStatement
public import Order25PrintedRowProfileRationalFloorStatement
public import Order25PrintedUnitGainNormalizationStatement
public import Order25PrintedWeightedPassageStatement
public import Order25TableABCDefectStatement
public import Order25TableABCOrbitStatement
public import Order25TableABCProjectiveStatement
import Order25FifthIntersectionSolution
import Order25FifthProfileClassification
import Order25FifthProfileNormal
import Order25SpectrumSolution
import Order25GapPairLiteralSolution
import Order25PrintedBerezinTransportSolution
import Order25PrintedCrossedPhysicalSolution
import Order25PrintedExceptionalSpectrumSolution
import Order25PrintedFixedFibreSolution
import Order25PrintedOneSidedSolution
import Order25PrintedOrdinarySolution
import Order25PrintedPhaseSolution
import Order25PrintedPlainOffFourierBoundSolution
import Order25PrintedPlainSpectralPageSolution
import Order25PrintedPlainSpectrumSolution
import Order25PrintedProfileOrbitSolution
import Order25PrintedRealMaxSolution
import Order25PrintedRowKernelFourierSolution
import Order25PrintedRowProfileRationalFloorSolution
import Order25PrintedUnitGainNormalizationSolution
import Order25PrintedWeightedPassageSolution
import Order25TableABCDefectSolution
import Order25TableABCOrbitSolution
import Order25TableABCProjectiveSolution

/-! The statement definitions are reproduced in their own namespace.
Each proof below applies the corresponding source theorem. -/
public section


namespace Census25.Order25.FifthCensus
open scoped ComplexConjugate
/-- Original row or column labels, ordered pairs over the field of five elements. -/
abbrev Axis := ZMod 5 × ZMod 5
/-- A complex matrix on the two labelled axes. -/
abbrev Square := Axis → Axis → ℂ
/-- Matrix transpose, without complex conjugation. -/
@[expose] def turn (H : Square) : Square := fun i j => H j i
/-- Every entry of a gain vector has complex modulus one. -/
@[expose] def unitGain (a : Axis → ℂ) : Prop := ∀ i, a i * conj (a i) = 1
/-- Fifth-root entries and row Gram matrix equal to 25 times the identity. -/
@[expose] def butson (H : Square) : Prop :=
  (∀ i j, H i j ^ 5 = 1) ∧
  ∀ i k, (∑ j, H i j * conj (H k j)) = if i=k then 25 else 0
/-- A nonconstant coordinate multiplier permutes the rows up to row phases. -/
@[expose] def translates (H : Square) : Prop :=
  ∃ (p : Equiv.Perm Axis) (a v : Axis → ℂ), unitGain a ∧ unitGain v ∧
    (∃ j k, v j ≠ v k) ∧ ∀ i j, H (p i) j = H i j * a i * v j
/-- Independent axis permutations and unit row and column phases, no transpose. -/
@[expose] def ordinary (H K : Square) : Prop :=
  ∃ (r c : Equiv.Perm Axis) (a b : Axis → ℂ), unitGain a ∧ unitGain b ∧
    ∀ i j, K i j = H (r i) (c j) * a i * b j
/-- A fifth-root Hadamard matrix admitting a row translation. -/
@[expose] def row (H : Square) : Prop := butson H ∧ translates H
/-- The corresponding condition on the columns. -/
@[expose] def column (H : Square) : Prop := butson H ∧ translates (turn H)
/-- Both a row and a column translation are present. -/
@[expose] def both (H : Square) : Prop := row H ∧ translates (turn H)
/-- The subclass admitting at least one of the two translations. -/
@[expose] def eligible (H : Square) : Prop := butson H ∧ (translates H ∨ translates (turn H))
/-- An eligible matrix ordinarily equivalent to its transpose. -/
@[expose] def stationary (H : Square) : Prop := eligible H ∧ ordinary (turn H) H
/-- The ordinary equivalence class restricted to eligible matrices. -/
@[expose] def ordinaryCell (H K : Square) : Prop := eligible K ∧ ordinary H K
/-- The eligible class with transpose allowed as well. -/
@[expose] def enlargedCell (H K : Square) : Prop :=
  eligible K ∧ (ordinary H K ∨ ordinary (turn H) K)
/-- Distinct class predicates represented in the specified family. -/
abbrev Catalogue (P : Square → Prop) (cell : Square → Square → Prop) :=
  {C : Square → Prop // ∃ H : Square, P H ∧ cell H = C}
end Census25.Order25.FifthCensus

namespace Census25.Order25.FifthCensus
/-- Normalize rephasings by one common scalar without changing either permutation. -/
@[expose] def printedUnitGainNormalizationClaim : Prop :=
  ∀ (H K : Square) (r c : Equiv.Perm Axis), butson H → butson K →
    (∀ a b : Axis → ℂ, unitGain a → unitGain b →
      (∀ i j, K i j = H (r i) (c j) * a i * b j) →
      (∀ i j, (a i * b j) ^ 5 = 1) ∧
      ∃ z : ℂ, z ≠ 0 ∧
        (∀ i, (a i * z) ^ 5 = 1) ∧ (∀ j, (b j / z) ^ 5 = 1) ∧
        ∀ i j, K i j = H (r i) (c j) * (a i * z) * (b j / z)) ∧
    ((∃ a b : Axis → ℂ, unitGain a ∧ unitGain b ∧
        ∀ i j, K i j = H (r i) (c j) * a i * b j) ↔
      (∃ a b : Axis → ℂ, (∀ i, a i ^ 5 = 1) ∧
        (∀ j, b j ^ 5 = 1) ∧
        ∀ i j, K i j = H (r i) (c j) * a i * b j))
end Census25.Order25.FifthCensus

namespace Census25.Order25.FifthCensus
/-- The seven class counts and symmetric representatives for stationary classes. -/
@[expose] def printedCensus : Prop :=
  Nat.card (Catalogue row ordinaryCell) = 284041 ∧
  Nat.card (Catalogue column ordinaryCell) = 284041 ∧
  Nat.card (Catalogue both ordinaryCell) = 5536 ∧
  Nat.card (Catalogue eligible ordinaryCell) = 562546 ∧
  Nat.card (Catalogue eligible enlargedCell) = 281683 ∧
  Nat.card (Catalogue both enlargedCell) = 3178 ∧
  Nat.card (Catalogue stationary ordinaryCell) = 820 ∧
  ∀ H : Square, stationary H →
    ∃ K : Square, eligible K ∧ ordinary H K ∧ ∀ i j, K i j = K j i
end Census25.Order25.FifthCensus

namespace Census25.Order25.Lines
/-- The five-element field for paired row and column coordinates. -/
abbrev F := ZMod 5
/-- Two field coordinates on each axis. -/
abbrev Axis := F × F
/-- Five direction permutations and a phase table with key index first. -/
structure Chart where
  π : F → Equiv.Perm F
  D : F → F → F
/-- Exponent at a labelled matrix entry in key-first coordinates. -/
@[expose] def A (B : Chart) (i j : Axis) : F :=
  i.2*j.1 + B.D j.1 i.1 + j.2*B.π j.1 i.1
/-- The additive Fourier chart with identity directions and phase zero. -/
@[expose] def Fourier : Chart where
  π := fun _ => Equiv.refl F
  D := fun _ _ => 0
/-- Shared evidence for the field structure in order-five calculations. -/
abbrev primeFiveFact : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
end Census25.Order25.Lines

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- The field of five elements, used also for exponents. -/
abbrev F := Census25.Order25.Lines.F
/-- The positive fifth-root character at the given exponent. -/
@[expose]
def phase (d : F) : ℂ := (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((5 : ℕ) : ℂ))) ^ d.val
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData
export Census25.Order25.FifthCensus.GapData (F)
/-- One permutation of the input field for each key. -/
abbrev Directions := F → Equiv.Perm F
/-- Exponents indexed by input first, then key. -/
abbrev Offsets := F → F → F
/-- The panel exponent on a given ordered row and column. -/
@[expose] def entry (π : Directions) (D : Offsets) (i j : Axis) : F :=
  i.2*j.1 + π j.1 i.1*j.2 + D i.1 j.1
/-- The matrix obtained by applying the fifth-root character entrywise. -/
@[expose] def panel (π : Directions) (D : Offsets) : Square := fun i j =>
  GapData.phase (entry π D i j)
/-- The profile with identity direction at every key. -/
@[expose] def plain : Directions := fun _ => Equiv.refl F
/-- Row translation characterizes panels; both translations characterize plain panels. -/
@[expose] def normalClaim : Prop :=
  ∀ H : Square, butson H →
    (translates H ↔ ∃ π D, ordinary H (panel π D)) ∧
    (translates H ∧ translates (turn H) ↔ ∃ D, ordinary H (panel plain D))
/-- A common input permutation and an invertible affine map on keys. -/
abbrev Actor := Equiv.Perm F × ({q : F // q ≠ 0} × F)
/-- The key map of the actor. -/
@[expose] def key (g : Actor) (k : F) : F := g.2.1.val*k + g.2.2
/-- Reindex the directions and precompose each with the same input permutation. -/
@[expose] def pull (g : Actor) (π : Directions) : Directions :=
  fun k => g.1.trans (π (key g k))
/-- Reindex both arguments of the offset by the same actor. -/
@[expose] def move (g : Actor) (D : Offsets) : Offsets :=
  fun s k => D (g.1 s) (key g k)
/-- At each key allow an independent invertible affine change of output. -/
@[expose] def aligned (π σ : Directions) : Prop :=
  ∃ a c : F → F, (∀ k, a k ≠ 0) ∧ ∀ k s, σ k s = a k * π k s + c k
/-- Equivalence of directions after a common actor and output alignment. -/
@[expose] def sameProfile (π σ : Directions) : Prop := ∃ g, aligned (pull g π) σ
/-- The actor preserves the given directions up to output alignment. -/
@[expose] def stabilizes (π : Directions) (g : Actor) : Prop := aligned (pull g π) π
/-- The offsets differ by the four allowed families of phase shifts. -/
@[expose] def strip (π : Directions) (D E : Offsets) : Prop :=
  ∃ f g j h : F → F, ∀ s k,
    E s k = D s k + (f s + g k + k*j s + π k s*h k)
/-- Offset classes modulo strip differences at fixed directions. -/
abbrev Phases (π : Directions) := Quot (strip π)
/-- The strip class of the given offset. -/
@[expose] def page (π : Directions) (D : Offsets) : Phases π := Quot.mk (strip π) D
/-- Pages reached by actors stabilizing the given profile. -/
@[expose] def orbit (π : Directions) (D : Offsets) : Set (Phases π) :=
  {x | ∃ g, stabilizes π g ∧ page π (move g D) = x}
/-- Classify profiles, then ordinary classes by stabilizer orbits of pages. -/
@[expose] def profileClaim : Prop :=
  (∀ π σ D, sameProfile π σ ↔ ∃ E, ordinary (panel π D) (panel σ E)) ∧
  (∀ π D E, page π D = page π E ↔ strip π D E) ∧
  (∀ π g, stabilizes π g →
     ∃ f : Phases π ≃ Phases π, ∀ D, f (page π D) = page π (move g D)) ∧
  ∀ π D E, ordinary (panel π D) (panel π E) ↔ orbit π D = orbit π E
end Census25.Order25.FifthCensus.ProfileData
end

namespace Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective
open GapData (F)
/-- A labelled word of 25 exponents. -/
abbrev Word := Axis → F
/-- Subtract the entry at the origin from every entry. -/
@[expose] def anchor (v : Word) : Word :=
  fun j => v j - v (0,0)
/-- Two words differ by a constant exactly when their anchored words agree. -/
@[expose] def constantSetoid : Setoid Word where
  r v w := anchor v = anchor w
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
/-- A word considered modulo constant offsets. -/
abbrev ProjectiveWord := Quotient constantSetoid
/-- Forget a word's constant term. -/
@[expose] def wordClass (v : Word) : ProjectiveWord :=
  Quotient.mk constantSetoid v
/-- Recover the unique representative zero at the origin. -/
@[expose] def readWord (q : ProjectiveWord) : Word :=
  Quotient.lift anchor (fun _ _ h => h) q
/-- Translation by the given projective word preserves the entire set of rows. -/
@[expose] def Moves (word : Axis → Word) (q : ProjectiveWord) : Prop :=
  (∀ i, ∃ l, wordClass (word l) =
    wordClass (fun j => word i j + readWord q j)) ∧
  (∀ l, ∃ i, wordClass (word l) =
    wordClass (fun j => word i j + readWord q j))
end Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity.TableProjective

noncomputable section
namespace Census25.Order25.FifthCensus.ProjectiveRows
open GapData (phase)
open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord Word readWord wordClass)
/-- Read each original matrix entry as the specified fifth root. -/
@[expose] def ReadsOriginal (H : Square) (e : Axis → Word) : Prop :=
  ∀ i j, H i j = phase (e i j)
/-- Projective class of an actual row of the exponent table. -/
@[expose] def originalRowClass (e : Axis → Word) (i : Axis) : ProjectiveWord :=
  wordClass (e i)
/-- Addition of words modulo constant offsets. -/
@[expose] def translateClass (q v : ProjectiveWord) : ProjectiveWord :=
  wordClass (fun j => readWord q j + readWord v j)
/-- Exponent readings exist and nontrivial row translations act without fixed rows. -/
@[expose] def originalProjectiveRowsClaim : Prop :=
  ∀ H : Square, butson H →
    (∃ e : Axis → Word, ReadsOriginal H e) ∧
    ∀ e : Axis → Word, ReadsOriginal H e →
      Function.Injective (originalRowClass e) ∧
      ∀ v : ProjectiveWord, Moves e v → v ≠ wordClass 0 → ∀ i : Axis,
        ∃! j : Axis, originalRowClass e j = translateClass (originalRowClass e i) v ∧ j ≠ i
end Census25.Order25.FifthCensus.ProjectiveRows
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProjectiveRows
open GapData (F phase)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord Word anchor wordClass)
open Census25.Order25.Lines (A Fourier)
/-- The complex Fourier matrix of the two-dimensional vector space. -/
@[expose] def standardFourierSquare : Square := fun i j => phase (A Fourier i j)
/-- All projective translations of the chosen row reading. -/
abbrev OriginalRowKernel (e : Axis → Word) := {q : ProjectiveWord // Moves e q}
/-- Row kernel sizes, the full-kernel Fourier case and alignment of its generators. -/
@[expose] def originalRowKernelFourierClaim : Prop :=
  originalProjectiveRowsClaim ∧
  ∀ H : Square, butson H →
    ∀ e : Axis → Word, ReadsOriginal H e →
      (Nat.card (OriginalRowKernel e) = 1 ↔ ¬ ∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) ∧
      (Nat.card (OriginalRowKernel e) = 1 ∨ Nat.card (OriginalRowKernel e) = 5 ∨
        Nat.card (OriginalRowKernel e) = 25) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ordinary standardFourierSquare H ∧
        (∃ P : Axis →ₗ[F] Word, Function.Injective P ∧
          ∀ v : Word, (∃ x : Axis, P x = v) ↔ v (0,0) = 0 ∧ Moves e (wordClass v)) ∧
        (∀ (i₀ : Axis) (w : Word),
          (∃ i : Axis, anchor (e i) = w) ↔
            ∃ v : Word, v (0,0) = 0 ∧ Moves e (wordClass v) ∧ w = anchor (e i₀) + v) ∧
        ∀ i₀ : Axis, ∃ R C : Equiv.Perm Axis,
          ∀ i j, (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0)) = A Fourier (R i) (C j)) ∧
      ((∃ q : ProjectiveWord, Moves e q ∧ q ≠ wordClass 0) →
        ¬ ordinary standardFourierSquare H → Nat.card (OriginalRowKernel e) = 5) ∧
      (Nat.card (OriginalRowKernel e) = 25 →
        ∀ (i₀ : Axis) (g h : Word), g (0,0) = 0 → h (0,0) = 0 →
          Moves e (wordClass g) → Moves e (wordClass h) → g ≠ 0 → h ≠ 0 →
          ∃ R C : Equiv.Perm Axis,
            (∀ j, h (C j) = g j) ∧
            ∀ i j, (e (R i) (C j) - e (R i) (0,0)) - (e i₀ (C j) - e i₀ (0,0)) =
              (e i j - e i (0,0)) - (e i₀ j - e i₀ (0,0)))
end Census25.Order25.FifthCensus.ProjectiveRows
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData
/-- Exponent tables with the fibre key first and the row input second. -/
abbrev PhysicalPhaseBoard := (F × F) → F
/-- The span of all changes from row, column and two origin adjustments. -/
@[expose] def physicalFourStrips (π : Directions) : Submodule F PhysicalPhaseBoard :=
  Submodule.span F {X | ∃ f g j h : F → F, ∀ k s,
    X (k,s) = f s + g k + k*j s + π k s*h k}
/-- Quotient dimensions for the ten labelled profile representatives. -/
@[expose] def printedPhaseClaim : Prop :=
  let direction : Fin 6 → Equiv.Perm F :=
    ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
      (Equiv.swap 2 3).trans (Equiv.swap 2 4),
      (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]
  let word : Fin 10 → Fin 5 → Fin 6 :=
    ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
      ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
      ![0,1,2,3,4], ![0,1,2,5,4]]
  let π : Fin 10 → Directions := fun i k =>
    direction (word i ⟨k.val,ZMod.val_lt k⟩)
  let dimension : Fin 10 → ℕ := ![9,8,7,7,7,7,7,7,7,7]
  ∀ i : Fin 10, Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (π i)) =
    dimension i
end Census25.Order25.FifthCensus.ProfileData
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData
open scoped BigOperators Classical
attribute [local instance] Census25.Order25.Lines.primeFiveFact
/-- Each direction fixes the two distinguished field values. -/
abbrev fixedNormalized (π : Directions) := ∀ k, π k 0 = 0 ∧ π k 1 = 1
/-- The same actor on phase-table slots in key-first order. -/
@[expose] def fixedSlotPerm (g : Actor) : Equiv.Perm (F × F) :=
  Equiv.prodCongr
    ((Equiv.mulLeft₀ g.2.1.val g.2.1.property).trans (Equiv.addRight g.2.2)) g.1
/-- Pullback along the slot permutation minus the identity. -/
@[expose] def fixedDifference (g : Actor) : PhysicalPhaseBoard →ₗ[F] PhysicalPhaseBoard :=
  LinearMap.funLeft F F (fixedSlotPerm g) - LinearMap.id
/-- Phase tables modulo the four kinds of adjustments. -/
abbrev FixedPhaseQuotient (π : Directions) := PhysicalPhaseBoard ⧸ physicalFourStrips π
/-- The quotient classes fixed by a given actor. -/
@[expose] def fixedPages (π : Directions) (g : Actor) :
    Submodule F (FixedPhaseQuotient π) :=
  ((physicalFourStrips π).comap (fixedDifference g)).map (physicalFourStrips π).mkQ
/-- The image of the difference operator after quotienting. -/
@[expose] def fixedMovementImage (π : Directions) (g : Actor) :
    Submodule F (FixedPhaseQuotient π) :=
  (LinearMap.range (fixedDifference g)).map (physicalFourStrips π).mkQ
/-- Codimension of the strips and movement image in the original 25 slots. -/
@[expose] def fixedRawExponent (π : Directions) (g : Actor) : ℕ :=
  25 - Module.finrank F ↥(physicalFourStrips π ⊔ LinearMap.range (fixedDifference g))
/-- A cycle of the permutation on phase-table slots. -/
abbrev FixedCycleTag (p : Equiv.Perm (F × F)) :=
  Quotient (Equiv.Perm.SameCycle.setoid p)
/-- Sum a phase table over each cycle. -/
@[expose] def fixedCycleScalars (p : Equiv.Perm (F × F)) (X : PhysicalPhaseBoard) :
    FixedCycleTag p → F := fun c =>
  ∑ i : F × F, if Quotient.mk (Equiv.Perm.SameCycle.setoid p) i = c then X i else 0
/-- The span of the cycle sums of the four kinds of adjustments. -/
@[expose] def fixedCycleStrips (p : Equiv.Perm (F × F)) (π : Directions) :
    Submodule F (FixedCycleTag p → F) :=
  Submodule.span F {z | ∃ X ∈ physicalFourStrips π, fixedCycleScalars p X = z}
/-- Codimension of the adjustment sums in the space indexed by cycles. -/
@[expose] def fixedCycleExponent (π : Directions) (g : Actor) : ℕ :=
  Nat.card (FixedCycleTag (fixedSlotPerm g)) -
    Module.finrank F (fixedCycleStrips (fixedSlotPerm g) π)
/-- Actors preserving a particular profile. -/
abbrev OriginalStableActors (π : Directions) := {g : Actor // stabilizes π g}
/-- Phase tables classified by ordinary equivalence in a fixed profile. -/
abbrev OriginalOrdinaryFibre (π : Directions) := Quot (fun D E : Offsets =>
  ordinary (panel π D) (panel π E))
/-- Fixed dimensions from two codimensions and the exact orbit average. -/
@[expose] def printedFixedFibreClaim : Prop :=
  ∀ π : Directions, fixedNormalized π →
    (∀ g : Actor, stabilizes π g →
      Module.finrank F (fixedPages π g) = fixedRawExponent π g ∧
      Module.finrank F (FixedPhaseQuotient π ⧸ fixedMovementImage π g) =
        fixedRawExponent π g ∧
      fixedRawExponent π g = fixedCycleExponent π g ∧
      Nat.card ↥(fixedPages π g) = 5 ^ fixedCycleExponent π g) ∧
    ((∑ a : OriginalStableActors π, (5 : ℕ) ^ fixedRawExponent π a.val) =
      Nat.card (OriginalStableActors π) * Nat.card (OriginalOrdinaryFibre π) ∧
      (∑ a : OriginalStableActors π, (5 : ℕ) ^ fixedRawExponent π a.val) /
        Nat.card (OriginalStableActors π) = Nat.card (OriginalOrdinaryFibre π))
end Census25.Order25.FifthCensus.ProfileData
end

namespace Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity
open ProfileData (F Directions)
/-- Six normalized representatives of permutations modulo affine output changes. -/
@[expose] def lexPerm : Fin 6 → Equiv.Perm F :=
  ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
    (Equiv.swap 2 3).trans (Equiv.swap 2 4),
    (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]
/-- The ten profile words in table order. -/
@[expose] def printedWord : Fin 10 → Fin 5 → Fin 6 :=
  ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
    ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
    ![0,1,2,3,4], ![0,1,2,5,4]]
/-- The directions associated with the indexed word. -/
@[expose] def printedProfile (n : Fin 10) : Directions := fun k =>
  lexPerm (printedWord n ⟨k.val, ZMod.val_lt k⟩)
namespace Roster
/-- Five labels, each chosen from the six normalized directions. -/
abbrev Words := F → Fin 6
/-- Decode each label to its permutation. -/
@[expose] def decodeWord (w : Words) : Directions := fun k => lexPerm (w k)
end Roster
end Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity

namespace Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
open ProfileData (sameProfile)
/-- Normalized words in the orbit of a given profile representative. -/
abbrev OrbitWord (i : Fin 10) := {w : Words // sameProfile (printedProfile i) (decodeWord w)}
/-- All ten labelled orbit sizes and unique membership of each of 7,776 words. -/
@[expose] def printedProfileOrbitClaim : Prop :=
  (∀ i : Fin 10, Nat.card (OrbitWord i) =
    (![6, 150, 300, 1200, 1200, 600, 1200, 2400, 600, 120] : Fin 10 → ℕ) i) ∧
  (∀ w : Words, ∃! i : Fin 10, sameProfile (printedProfile i) (decodeWord w)) ∧
  Nat.card Words = 7776
end Census25.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData
/-- The ordinary class count for each profile separately. -/
@[expose] def printedOrdinaryClaim : Prop :=
  let direction : Fin 6 → Equiv.Perm F :=
    ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
      (Equiv.swap 2 3).trans (Equiv.swap 2 4),
      (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]
  let word : Fin 10 → Fin 5 → Fin 6 :=
    ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
      ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
      ![0,1,2,3,4], ![0,1,2,5,4]]
  let π : Fin 10 → Directions := fun i k =>
    direction (word i ⟨k.val,ZMod.val_lt k⟩)
  let count : Fin 10 → ℕ :=
    ![5536,25850,12250,39375,39375,20375,39375,78125,19700,4080]
  ∀ i : Fin 10, Nat.card (Quot (fun D E : Offsets =>
    ordinary (panel (π i) D) (panel (π i) E))) = count i
end Census25.Order25.FifthCensus.ProfileData
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- A row or column label, with its original two coordinates. -/
abbrev Site := Axis
/-- A matrix of exponents indexed by the original sites. -/
abbrev EMatrix := Site → Site → F
/-- A two-coordinate table of phase exponents. -/
abbrev PhaseTable := Site → F
/-- Lift the entire exponent matrix to fifth roots of unity. -/
@[expose] def entries (A : EMatrix) : Square := fun i j => phase (A i j)
/-- Exchange the row and column indices of an exponent matrix. -/
@[expose] def transposed (A : EMatrix) : EMatrix := fun i j => A j i
/-- The lifted matrix is a fifth-root Hadamard matrix. -/
@[expose] def isButson (A : EMatrix) : Prop := butson (entries A)
/-- The lifted rows admit a nontrivial projective translation. -/
@[expose] def hasRowTranslation (A : EMatrix) : Prop := translates (entries A)
/-- The lifted columns admit a nontrivial projective translation. -/
@[expose] def hasColumnTranslation (A : EMatrix) : Prop := translates (turn (entries A))
/-- Compare the lifted matrices under ordinary equivalence only. -/
@[expose] def ordinaryEquiv (A B : EMatrix) : Prop :=
  Census25.Order25.FifthCensus.ordinary (entries A) (entries B)
/-- All 625 ordered entry positions. -/
abbrev Grid := Site × Site
/-- Three field elements specifying a centered phase. -/
abbrev Params := F × F × F
/-- A table of infinitesimal phase changes over the chosen scalar field. -/
abbrev Motion (K : Type) := Site → Site → K
/-- Berezin matrix on the ordered entries at the specified nonzero clock. -/
@[expose] def angular (A : EMatrix) (w : Fˣ) : Matrix Grid Grid ℂ :=
  Matrix.of fun x y => (25 : ℂ)⁻¹ * phase
    ((w : F) * (A x.1 y.2 + A y.1 x.2 - A x.1 x.2 - A y.1 y.2))
/-- The reference characteristic polynomial for the order-25 Fourier matrix. -/
@[expose] def fourier : Polynomial ℂ :=
  (Polynomial.X - 1) ^ 25 * (Polynomial.X ^ 5 - 1) ^ 120
/-- Eligible matrices without the reference polynomial at clock one. -/
@[expose] def domain (A : EMatrix) : Prop :=
  isButson A ∧ (hasRowTranslation A ∨ hasColumnTranslation A) ∧
    (angular A 1).charpoly ≠ fourier
/-- The linearized row orthogonality sum for two fixed rows. -/
@[expose] def residual {K : Type} [Field K] [Algebra K ℂ]
    (A : EMatrix) (V : Motion K) (i r : Site) : ℂ :=
  ∑ j : Site, phase (A i j - A r j) * algebraMap K ℂ (V i j - V r j)
/-- Motions with zero residuals and the marked row and column fixed. -/
@[expose] def velocities (K : Type) [Field K] [Algebra K ℂ]
    (A : EMatrix) (c : Site) : Set (Motion K) :=
  {V | (∀ i r : Site, i ≠ r → residual A V i r = 0) ∧
    (∀ j : Site, V c j = 0) ∧ (∀ i : Site, V i c = 0)}
/-- Dimension over the stated field after fixing the axes through the origin. -/
@[expose] def defect (K : Type) [Field K] [Algebra K ℂ] (A : EMatrix) : ℕ :=
  Module.finrank K (Submodule.span K (velocities K A (0, 0)))
/-- Real defect minus rational defect as a signed integer. -/
@[expose] def signed (A : EMatrix) : ℤ :=
  (defect ℝ A : ℤ) - (defect ℚ A : ℤ)
/-- The set of attained off-Fourier gaps in the translation subclass. -/
@[expose] def values : Set ℤ :=
  {g | ∃ A : EMatrix, domain A ∧ signed A = g}
/-- Exchange inputs 3 and 4 only at key 4. -/
@[expose] def specialLabel (s k : F) : F :=
  if k = 4 then (if s = 3 then 4 else if s = 4 then 3 else s) else s
/-- The exceptional panel in exponent coordinates, with arbitrary offset. -/
@[expose] def chart (D : PhaseTable) : EMatrix := fun i j =>
  i.2 * j.1 + specialLabel i.1 j.1 * j.2 + D (i.1, j.1)
/-- The displayed exceptional panel with nonzero offsets at keys 2 and 3. -/
@[expose] def witness : EMatrix :=
  chart (fun p => if p.2 = 2 then p.1 - p.1 ^ 3 else
    if p.2 = 3 then 2 * p.1 ^ 3 + 2 * p.1 ^ 2 + p.1 else 0)
/-- The panel with the same directions and zero offset. -/
@[expose] def mate : EMatrix := chart 0
/-- The three-parameter exceptional phase centered at input 1 and key 4. -/
@[expose] def shifted (z : Params) : EMatrix :=
  chart (fun p =>
    let u := p.1 - 1
    let v := p.2 - 4
    z.1 * u ^ 2 * v ^ 2 + z.2.1 * u ^ 2 * v ^ 3 + z.2.2 * u ^ 3 * v ^ 2)
/-- Nonzero centered phases up to ordinary equivalence and transpose. -/
@[expose] def locus (A : EMatrix) : Prop :=
  ∃ z : Params, z ≠ (0, 0, 0) ∧
    (ordinaryEquiv A (shifted z) ∨ ordinaryEquiv (transposed A) (shifted z))
/-- Members of the off-Fourier domain with defect gap 48. -/
abbrev Attainer := {A : EMatrix // domain A ∧ signed A = 48}
/-- Ordinary equivalence restricted to the actual attaining matrices. -/
@[expose] def ordinary (A B : Attainer) : Prop := ordinaryEquiv A.val B.val
/-- Ordinary equivalence on the attaining matrices with transpose allowed. -/
@[expose] def extended (A B : Attainer) : Prop :=
  ordinary A B ∨ ordinaryEquiv (transposed A.val) B.val
/-- Sharp gap, matched-clock example, equality locus and both quotient counts. -/
@[expose] def offFourierGap : Prop :=
  IsGreatest values 48 ∧ domain witness ∧ domain mate ∧
  signed witness = 48 ∧ defect ℝ witness = 64 ∧ defect ℝ mate = 64 ∧
  defect ℚ witness = 16 ∧ defect ℚ mate = 40 ∧
  (∀ w : Fˣ, (angular witness w).charpoly = (angular mate w).charpoly) ∧
  (∀ A : EMatrix, domain A → (signed A = 48 ↔ locus A)) ∧
  Nat.card (Quot ordinary) = 26 ∧ Nat.card (Quot extended) = 13
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData
open GapPair.Projected.FourierRigidity (printedProfile)
/-- Real defect ceilings for the ten profiles, attained at phase zero. -/
@[expose] def printedRealMaxClaim : Prop :=
  let π : Fin 10 → Directions := printedProfile
  let board (i : Fin 10) (D : GapData.PhaseTable) : GapData.EMatrix :=
    fun u v => u.2*v.1 + D (u.1,v.1) + v.2*π i v.1 u.1
  let ceiling : Fin 10 → ℕ := ![96,64,40,36,32,32,32,28,32,32]
  ∀ i : Fin 10,
    (∀ D : GapData.PhaseTable, GapData.defect ℝ (board i D) ≤ ceiling i) ∧
    GapData.defect ℝ (board i 0) = ceiling i ∧
    IsGreatest {d : ℕ | ∃ A : GapData.EMatrix,
      (∃ D : GapData.PhaseTable, GapData.ordinaryEquiv (board i D) A) ∧
      GapData.defect ℝ A = d} (ceiling i)
end Census25.Order25.FifthCensus.ProfileData
end

noncomputable section
namespace Census25.Order25.FifthCensus.ProfileData.OneSided
open GapData (F)
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)
/-- Exchange inputs zero and one only in the fibre with key zero. -/
@[expose] def printedOneSidedDirections : Directions :=
  fun k => if k = 0 then Equiv.swap (0 : F) 1 else Equiv.refl F
/-- Exponent table for that example, with no added phase. -/
@[expose] def printedOneSidedWord : Axis → Axis → F :=
  entry printedOneSidedDirections 0
/-- Row and column kernel orders modulo constants. -/
@[expose] def kernelOrders (X : Axis → Axis → F) : ℕ × ℕ :=
  (Nat.card {q : ProjectiveWord // Moves X q},
    Nat.card {q : ProjectiveWord // Moves (fun i j => X j i) q})
/-- The example has kernel orders five and one; transpose reverses the pair. -/
@[expose] def printedOneSidedTranslationClaim : Prop :=
  butson (panel printedOneSidedDirections 0) ∧
  kernelOrders printedOneSidedWord = (5,1) ∧
  kernelOrders (fun i j => printedOneSidedWord j i) = (1,5)
end Census25.Order25.FifthCensus.ProfileData.OneSided
end

namespace Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
/-- Coefficients in degrees two, three and four over the five-element field. -/
abbrev Triple := (ZMod 5) × (ZMod 5) × (ZMod 5)
/-- The nine mixed coefficients of a reduced plain phase. -/
abbrev Grid := Triple × Triple × Triple
namespace Affine
/-- Exchange the two exponent indices. -/
@[expose] def tr (b : Grid) : Grid :=
  ((b.1.1,b.2.1.1,b.2.2.1),(b.1.2.1,b.2.1.2.1,b.2.2.2.1),
   (b.1.2.2,b.2.1.2.2,b.2.2.2.2))
/-- Pull back by t x + z and discard the constant and linear terms. -/
@[expose] def shift (t z : (ZMod 5)) (v : Triple) : Triple :=
  (t^2*(v.1+3*z*v.2.1+6*z^2*v.2.2),t^3*(v.2.1+4*z*v.2.2),t^4*v.2.2)
/-- Act on the second index of the coefficient board. -/
@[expose] def right (t z : (ZMod 5)) (b : Grid) : Grid :=
  (shift t z b.1,shift t z b.2.1,shift t z b.2.2)
/-- Exchange the indices first, then apply the affine substitution. -/
@[expose] def J (t z : (ZMod 5)) (b : Grid) : Grid := right t z (tr b)
/-- A nonzero slope in the field of five elements. -/
abbrev Slope := {t : (ZMod 5) // t ≠ 0}
/-- An invertible affine map represented by its slope and translation. -/
abbrev Aff := Slope × (ZMod 5)
/-- Tag identity, proper translations, then slopes minus one, two and three. -/
@[expose] def crossedType (c : Aff) : Fin 5 :=
  if c.1.val = 1 then (if c.2 = 0 then 0 else 1)
  else if c.1.val = 4 then 2 else if c.1.val = 2 then 3 else 4
end Affine
end Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale

namespace Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
/-- Fixed dimensions and label multiplicities of all twenty crossed affine maps. -/
@[expose] def printedCrossedAffineClaim : Prop :=
  (∀ c : Aff, ∃ K : Submodule (ZMod 5) Grid,
    (∀ x : Grid, x ∈ K ↔ x = J c.1.val c.2 x) ∧
      Module.finrank (ZMod 5) K = (![6, 2, 3, 1, 1] : Fin 5 → ℕ) (crossedType c)) ∧
  (∀ i : Fin 5, (Finset.univ.filter (fun c : Aff => crossedType c = i)).card =
    (![1, 4, 5, 5, 5] : Fin 5 → ℕ) i)
end Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

noncomputable section
namespace Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
namespace Affine

open Census25.Order25.FifthCensus.ProfileData (PhysicalPhaseBoard physicalFourStrips Offsets)

/-- The physical phase quotient and its original ordered translation labels.
The first input of a board is k. The first input of an offset table is s. -/
@[expose] def printedCrossedPhysicalClaim : Prop :=
  let P := physicalFourStrips Census25.Order25.FifthCensus.ProfileData.plain
  let q := P.mkQ
  let move : Aff → PhysicalPhaseBoard → PhysicalPhaseBoard :=
    fun c X i => X (i.2,c.1.val*i.1+c.2)
  printedCrossedAffineClaim ∧
  (∀ D E : Offsets, q (fun i => D i.2 i.1) = q (fun i => E i.2 i.1) ↔
    Census25.Order25.FifthCensus.ProfileData.strip
      Census25.Order25.FifthCensus.ProfileData.plain D E) ∧
  ∃ T : Grid ≃ₗ[ZMod 5] (PhysicalPhaseBoard ⧸ P),
    (∀ b : Grid, T b = q (fun i =>
      (b.1.1*i.1^2 + b.1.2.1*i.1^3 + b.1.2.2*i.1^4)*i.2^2 +
      (b.2.1.1*i.1^2 + b.2.1.2.1*i.1^3 + b.2.1.2.2*i.1^4)*i.2^3 +
      (b.2.2.1*i.1^2 + b.2.2.2.1*i.1^3 + b.2.2.2.2*i.1^4)*i.2^4)) ∧
    (∀ c : Aff, ∀ X : PhysicalPhaseBoard,
      q (move c X) = T (J c.1.val c.2 (T.symm (q X)))) ∧
    ∀ c : Aff, ∃ U : Submodule (ZMod 5) (PhysicalPhaseBoard ⧸ P),
      (∀ X : PhysicalPhaseBoard, q X ∈ U ↔ q X = q (move c X)) ∧
      Module.finrank (ZMod 5) U = (![6,2,3,1,1] : Fin 5 → ℕ) (crossedType c)

end Affine
end Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale
end

noncomputable section
namespace Census25.Order25.FifthCensus.SixTables
/-- The coefficient triples 000, 100, 200, 010, 001 and 011 in that order. -/
@[expose] def code (n : Fin 6) : ZMod 5 × ZMod 5 × ZMod 5 :=
  if n = 0 then (0,0,0) else if n = 1 then (1,0,0) else
  if n = 2 then (2,0,0) else if n = 3 then (0,1,0) else
  if n = 4 then (0,0,1) else (0,1,1)
/-- The plain exponent panel belonging to the indexed triple. -/
@[expose] def member (n : Fin 6) (i j : Axis) : ZMod 5 :=
  i.2 * j.1 + i.1 * j.2 +
    i.1 ^ 2 * j.1 ^ 2 * ((code n).1 + (code n).2.1 * i.1 + (code n).2.2 * j.1)
end Census25.Order25.FifthCensus.SixTables
end

noncomputable section
namespace Census25.Order25.FifthCensus.Spectra
open GapData (EMatrix isButson hasRowTranslation hasColumnTranslation
  transposed angular fourier ordinaryEquiv defect signed)
open SixTables (member)
/-- The union of the two translation classes before any spectral restriction. -/
@[expose] def scope (A : EMatrix) : Prop :=
  isButson A ∧ (hasRowTranslation A ∨ hasColumnTranslation A)
/-- Matrices in scope with the Fourier characteristic polynomial at clock one. -/
@[expose] def spectral (A : EMatrix) : Prop := scope A ∧ (angular A 1).charpoly = fourier
/-- Matrices in scope with defect gap 80. -/
@[expose] def best (A : EMatrix) : Prop := scope A ∧ signed A = 80
/-- Ordinary equivalence or ordinary equivalence after transpose. -/
@[expose] def join (A B : EMatrix) : Prop := ordinaryEquiv A B ∨ ordinaryEquiv (transposed A) B
/-- Number of quotient classes in a specified matrix family. -/
@[expose] def count (P : EMatrix → Prop) (R : EMatrix → EMatrix → Prop) : ℕ :=
  Nat.card (Quot (fun a b : {A : EMatrix // P A} => R a.val b.val))
/-- All signed gaps in the translation subclass. -/
@[expose] def gaps : Set ℤ := {z | ∃ A : EMatrix, scope A ∧ signed A=z}
/-- Rational defect prescribed for each of the six indexed matrices. -/
@[expose] def rationalAt (n : Fin 6) : ℕ := if n=0 then 96 else if n=5 then 20 else 16
/-- Indices attaining the gap 80. -/
abbrev wins (n : Fin 6) : Prop := n=1 ∨ n=2 ∨ n=3 ∨ n=4
/-- Identification of indices 3 and 4 under transpose, and no other merger. -/
abbrev merge (n m : Fin 6) : Prop := n=m ∨ (n=3 ∧ m=4) ∨ (n=4 ∧ m=3)
/-- Fourier classification, individual defects, sharp gap and class identifications. -/
@[expose] def claim : Prop :=
  count spectral ordinaryEquiv = 6 ∧
  (∀ A : EMatrix, scope A → ((angular A 1).charpoly = fourier ↔
       ∃ n : Fin 6, ordinaryEquiv A (member n))) ∧
  (∀ n : Fin 6, spectral (member n) ∧
      defect ℝ (member n) = 96 ∧ defect ℚ (member n) = rationalAt n) ∧
  (∀ A : EMatrix, scope A → ∀ n : Fin 6, ordinaryEquiv A (member n) →
      defect ℝ A = 96 ∧ defect ℚ A = rationalAt n) ∧
  IsGreatest gaps 80 ∧
  count best ordinaryEquiv = 4 ∧
  count spectral join = 5 ∧ count best join = 3 ∧
  (∀ A : EMatrix, scope A → (signed A = 80 ↔
       ∃ n : Fin 6, wins n ∧ ordinaryEquiv A (member n))) ∧
  ∀ n m : Fin 6, (ordinaryEquiv (member n) (member m) ↔ n=m) ∧
    (join (member n) (member m) ↔ merge n m)
end Census25.Order25.FifthCensus.Spectra
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
open scoped BigOperators Classical ComplexConjugate
open Matrix
/-- One row map in the ordered linearized orthogonality equations. -/
@[expose] def orderedBerezinBlock (H : Square) (rowAt : Grid → Site) : Matrix Grid Grid ℂ :=
  Matrix.of fun (i,l) (r,y) => if rowAt (i,l) = r then H i y * conj (H l y) else 0
/-- Solution dimension over the velocity field before removing row and column phases. -/
@[expose] def orderedBerezinDimension (K : Type) [Field K] [Algebra K ℂ] (A : EMatrix) : ℕ :=
  Module.finrank K ↥(Submodule.span K {V : Matrix Site Site K |
    ∀ i l : Site, residual A (fun x y => V x y) i l = 0})
/-- Angular unitarity and the primary and joint interpretations of the two dimensions. -/
@[expose] def printedBerezinTransportClaim : Prop :=
  ∀ A : EMatrix, isButson A →
    (∀ w : Fˣ,
      let H := entries (fun i j => (w : F) * A i j)
      let X := orderedBerezinBlock H Prod.fst
      let Y := orderedBerezinBlock H Prod.snd
      Xᴴ * X = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      Yᴴ * Y = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      (25 : ℂ)⁻¹ • (Xᴴ * Y) = angular A w ∧
      angular A w = X⁻¹ * Y ∧
      (angular A w)ᴴ * angular A w = 1 ∧
      ∀ v : Grid → ℂ, (angular A w *ᵥ v = v ↔
        ∀ i l, residual (fun x y => (w : F) * A x y) (fun x y => v (x,y)) i l = 0)) ∧
    orderedBerezinDimension ℝ A =
      Module.finrank ℂ ↥(LinearMap.ker ((angular A 1).mulVecLin - LinearMap.id)) ∧
    orderedBerezinDimension ℚ A =
      Module.finrank ℂ ↥(⨅ w : Fˣ, LinearMap.ker ((angular A w).mulVecLin - LinearMap.id))
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
open Matrix
/-- Unnormalized Fourier change in the two inner matrix coordinates. -/
@[expose] def weightedVelocityFourier (V : Matrix Site Site ℂ) (s d k x : F) : ℂ :=
  ∑ a : Site, phase (d * a.2 - a.1 * x) * V (s, a.1) (k, a.2)
/-- The angular matrix at the inverse embedding becomes a weighted permutation. -/
@[expose] def printedWeightedOperatorClaim : Prop :=
  ∀ (w : Fˣ) (P : F → Equiv.Perm F) (D : PhaseTable)
    (V : Matrix Site Site ℂ) (s d k x : F),
    let j := k + (w : F) * x
    let r := (P k).symm (P k s - (w : F) * d)
    let d' := ((w⁻¹ : Fˣ) : F) * (P j s - P j r)
    let A := Census25.Order25.Lines.A ⟨P, fun k s => D (s, k)⟩
    let Y : Matrix Site Site ℂ := Matrix.of fun i j =>
      (angular A w⁻¹ *ᵥ (fun z => V z.1 z.2)) (i, j)
    weightedVelocityFourier Y s d k x =
      phase (((w⁻¹ : Fˣ) : F) * (D (s, j) - D (r, j) + D (r, k) - D (s, k))) *
        weightedVelocityFourier V r d' j x
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- The weighted identity, invertibility of the Fourier change and of each index move. -/
@[expose] def printedWeightedFullClaim : Prop :=
  printedWeightedOperatorClaim ∧
    Function.Bijective (fun (M : Matrix Site Site ℂ) (z : F × F × F × F) =>
      weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ (w : Fˣ) (P : F → Equiv.Perm F),
      Function.Bijective (fun (z : F × F × F × F) =>
        let s := z.1
        let d := z.2.1
        let k := z.2.2.1
        let x := z.2.2.2
        let j := k + (w : F)*x
        let r := (P k).symm (P k s - (w : F)*d)
        (r, ((w⁻¹ : Fˣ) : F)*(P j s - P j r), j, x))
open scoped BigOperators Classical
/-- The primary permutation in state order ((s,k),(x,-d)). -/
@[expose] def primaryFrequencyStep (π : ProfileData.Directions) (z : Grid) : Grid :=
  let r := (π z.1.2).symm (π z.1.2 z.1.1 + z.2.2)
  let j := z.1.2 + z.2.1
  ((r,j),(z.2.1,π j r - π j z.1.1))
/-- Exponent of the outgoing fifth-root factor, with the displayed sign. -/
@[expose] def primaryFrequencyGain (π : ProfileData.Directions) (D : PhaseTable)
    (z : Grid) : F :=
  let y := (primaryFrequencyStep π z).1
  D (z.1.1,y.2) - D y + D (y.1,z.1.2) - D z.1
/-- One orbit of the actual step, including the case of a fixed point. -/
abbrev PrimaryCycleSites (p : Equiv.Perm Grid) (z : Grid) :=
  {y : Grid // p.SameCycle z y}
/-- Total gain over the orbit, including the closing edge. -/
@[expose] def primaryCycleCharge (p : Equiv.Perm Grid) (π : ProfileData.Directions)
    (D : PhaseTable) (z : Grid) : F :=
  ∑ y : PrimaryCycleSites p z, primaryFrequencyGain π D y.val
/-- The complex fixed space on that orbit. -/
@[expose] def primaryCycleFixed (p : Equiv.Perm Grid) (π : ProfileData.Directions)
    (D : PhaseTable) (z : Grid) : Submodule ℂ (PrimaryCycleSites p z → ℂ) :=
  Submodule.span ℂ {v | ∀ y : PrimaryCycleSites p z,
    v y = phase (primaryFrequencyGain π D y.val) *
      v ⟨p y.val,y.property.apply_right⟩}
/-- The orbit criterion and the dimensions forced by the Fourier polynomial. -/
@[expose] def printedPrimaryCycleAndDimensionClaim : Prop :=
  (∀ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid,
    (∀ z, p z = primaryFrequencyStep π z) ∧
    ∀ D z,
      ((∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0) ↔ primaryCycleCharge p π D z = 0) ∧
      (primaryCycleCharge p π D z = 0 → Module.finrank ℂ ↥(primaryCycleFixed p π D z) = 1)) ∧
  (∀ A : EMatrix, isButson A → (angular A 1).charpoly = fourier →
    Module.finrank ℂ ↥(LinearMap.ker ((angular A 1).mulVecLin - LinearMap.id)) = 145 ∧
    defect ℝ A = 96)
open scoped Classical ComplexConjugate Matrix
open ProfileData (Directions plain sameProfile)
open GapPair.Projected.FourierRigidity (printedProfile)
/-- Weighted transport, orbit counts, marked bounds and unitary row-column duality. -/
@[expose] def printedWeightedPassageClaim : Prop :=
  let board (π : Directions) (D : PhaseTable) := Lines.A ⟨π,fun k s => D (s,k)⟩
  printedWeightedFullClaim ∧
  printedPrimaryCycleAndDimensionClaim ∧
  ProfileData.printedRealMaxClaim ∧
  (∀ π : Directions, ∃ p : Equiv.Perm Grid,
    (∀ i, p i = primaryFrequencyStep π i) ∧
    (∀ s d k x : F,
      let r := (π k).symm (π k s - d)
      let j := k + x
      p ((s,k),(x,-d)) = ((r,j),(x,-(π j s - π j r))) ∧
      ∀ D : PhaseTable, primaryFrequencyGain π D ((s,k),(x,-d)) =
        D (s,j) - D (r,j) + D (r,k) - D (s,k)) ∧
    ∀ D : PhaseTable, defect ℝ (board π D) ≤ defect ℝ (board π 0) ∧
      defect ℝ (board π D) + 49 =
        (Finset.univ.filter fun c : Quotient (Equiv.Perm.SameCycle.setoid p) =>
          primaryCycleCharge p π D c.out = 0).card) ∧
  (∀ i : Fin 10, ∃ p : Equiv.Perm Grid,
    (∀ z, p z = primaryFrequencyStep (printedProfile i) z) ∧
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) =
      (![145,113,89,85,81,81,81,77,81,81] : Fin 10 → ℕ) i) ∧
  (∀ π : Directions, ¬ sameProfile plain π → ∀ D : PhaseTable, ∀ A : EMatrix,
    (ordinaryEquiv (board π D) A ∨ ordinaryEquiv (transposed (board π D)) A) →
      defect ℝ A ≤ 64 ∧ signed A < 80) ∧
  (∀ A : EMatrix, isButson A →
    (∀ (K : Type) [Field K] [Algebra K ℂ], ∀ V : Motion K,
      (∀ i r, residual A V i r = 0) ↔
        (∀ i r, residual (transposed A) (fun x y => V y x) i r = 0)) ∧
    defect ℝ A = defect ℝ (transposed A) ∧ defect ℚ A = defect ℚ (transposed A)) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ V : ι → ι → ℂ,
      (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
        (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0))
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.Spectra.PlainSpectrum
open GapData (angular fourier)
open ProfileData (F Offsets entry page plain)
/-- A plain offset with only the three indicated mixed powers. -/
@[expose] def printedSparseOffset (p : F × F × F) : Offsets :=
  fun s k => s^2*k^2*(p.1 + p.2.1*s + p.2.2*k)
/-- The plain Fourier locus has a unique three-coordinate phase modulo adjustments. -/
@[expose] def printedPlainSpectrumClaim : Prop :=
  ∀ D : Offsets, (angular (entry plain D) 1).charpoly = fourier ↔
    ∃! p : F × F × F, page plain (printedSparseOffset p) = page plain D
end Census25.Order25.FifthCensus.Spectra.PlainSpectrum
end

noncomputable section
namespace Census25.Order25.FifthCensus.Spectra.TableABC
open Census25.Order25.FifthCensus.ProfileData (Phases orbit plain)
open Census25.Order25.FifthCensus.SixTables (member)
/-- Phase classes in the orbit of one of the six tabulated offsets. -/
abbrev PrintedMemberPageOrbit (n : Fin 6) :=
  {q : Phases plain // q ∈ orbit plain (fun s k => member n (s,0) (k,0))}
/-- Sizes of those six orbits before identifying them as ordinary classes. -/
@[expose] def printedOrbitSizeClaim : Prop :=
  ∀ n : Fin 6, Nat.card (PrintedMemberPageOrbit n) =
    (if n = 0 then 1 else if n = 1 ∨ n = 2 then 2 else if n = 5 then 80 else 20)
end Census25.Order25.FifthCensus.Spectra.TableABC
end

noncomputable section
namespace Census25.Order25.FifthCensus.Spectra.TableABC
open GapPair.Projected.FourierRigidity.TableProjective (Moves ProjectiveWord)
/-- Both translation kernel orders for each of the six tabulated matrices. -/
@[expose] def printedProjectiveKernelClaim : Prop :=
  ∀ n : Fin 6,
    let k : ℕ := if n = 0 then 25 else 5
    Nat.card {q : ProjectiveWord // Moves (SixTables.member n) q} = k ∧
    Nat.card {q : ProjectiveWord // Moves (fun i j => SixTables.member n j i) q} = k
end Census25.Order25.FifthCensus.Spectra.TableABC
end

noncomputable section
namespace Census25.Order25.FifthCensus.Spectra.TableABC
open Census25.Order25.FifthCensus.GapData (defect)
open Census25.Order25.FifthCensus.SixTables (member)
open Census25.Order25.FifthCensus.Spectra (rationalAt)
/-- Every listed representative has real defect 96. -/
@[expose] def printedRealDefectClaim : Prop :=
  ∀ n : Fin 6, defect ℝ (member n) = 96
/-- The rational defect for each representative in table order. -/
@[expose] def printedRationalDefectClaim : Prop :=
  ∀ n : Fin 6, defect ℚ (member n) = rationalAt n
end Census25.Order25.FifthCensus.Spectra.TableABC
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- Plain phase classes with the reference primary characteristic polynomial. -/
abbrev PrintedPlainSpectralPage :=
  {q : ProfileData.Phases ProfileData.plain //
    ∃ T : PhaseTable,
      q = ProfileData.page ProfileData.plain (fun s k => T (s,k)) ∧
      (angular (ProfileData.entry ProfileData.plain (fun s k => T (s,k))) 1).charpoly =
        fourier}
/-- Exactly 125 such phase classes, before taking ordinary equivalence. -/
@[expose] def printedPlainSpectralPageClaim : Prop :=
  Nat.card PrintedPlainSpectralPage = 125
end Census25.Order25.FifthCensus.GapData
end

namespace Census25.Order25.FifthCensus.GapData
/-- Every direction choice and phase gives rational defect at least 16. -/
@[expose] def printedRowProfileRationalFloorClaim : Prop :=
  ∀ (P : ProfileData.Directions) (T : PhaseTable),
    16 ≤ defect ℚ (ProfileData.entry P (fun s k => T (s,k)))
end Census25.Order25.FifthCensus.GapData

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- The exponent table with all directions the identity. -/
@[expose] def printedPlainBoundBoard (D : PhaseTable) : EMatrix :=
  ProfileData.entry ProfileData.plain (fun s k => D (s,k))
/-- Outside the Fourier spectrum the plain real defect and gap are at most 56 and 40. -/
@[expose] def printedPlainOffFourierBoundClaim : Prop :=
  ∀ D : PhaseTable,
    (angular (printedPlainBoundBoard D) 1).charpoly ≠ fourier →
    defect ℝ (printedPlainBoundBoard D) ≤ 56 ∧ signed (printedPlainBoundBoard D) ≤ 40
end Census25.Order25.FifthCensus.GapData
end

noncomputable section
namespace Census25.Order25.FifthCensus.GapData
/-- The common polynomial from 25 singletons, 56 five-cycles and 32 ten-cycles. -/
@[expose] def printedExceptionalPolynomial : Polynomial ℂ :=
  (Polynomial.X-1)^25 * (Polynomial.X^5-1)^56 * (Polynomial.X^10-1)^32
/-- Both exceptional boards have this polynomial at every matched embedding. -/
@[expose] def printedExceptionalSpectrumClaim : Prop :=
  ∀ w : Fˣ,
    (angular witness w).charpoly = printedExceptionalPolynomial ∧
    (angular mate w).charpoly = printedExceptionalPolynomial
end Census25.Order25.FifthCensus.GapData
end

namespace Order25Comparator
open Census25.Order25.FifthCensus
open Census25.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
/-- Unit rephasings between fifth-root matrices can be made fifth-root rephasings. -/
theorem unitGainNormalization : printedUnitGainNormalizationClaim :=
  LegendrePairs.Order25.FifthCensus.printedUnitGainNormalization
/-- Count ordinary and transpose-adjoined classes, including the intersection. -/
theorem translationCensus : printedCensus :=
  LegendrePairs.Order25.FifthCensus.Intersection.answer
/-- Characterize row translation and simultaneous row and column translation. -/
theorem normalForms : ProfileData.normalClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.normal_form
/-- Identify the full row kernel with the Fourier case and align the generators. -/
theorem largeRowKernel : ProjectiveRows.originalRowKernelFourierClaim :=
  LegendrePairs.Order25.FifthCensus.ProjectiveRows.originalRowKernelFourier
/-- Classify the labelled panels up to ordinary equivalence. -/
theorem profileOrbits : ProfileData.profileClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.profiles
/-- Compute fixed phase classes and the orbit average in one normalized profile. -/
theorem fixedFibre : ProfileData.printedFixedFibreClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.printedFixedFibre
/-- The ten profile orbits partition all normalized words with the listed sizes. -/
theorem profileOrbitSizes :
    GapPair.Projected.FourierRigidity.Roster.printedProfileOrbitClaim :=
  LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster.printedProfileOrbit
/-- The phase quotients have dimensions nine, eight, then seven in all other cases. -/
theorem phaseDimensions : ProfileData.printedPhaseClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.printedPhaseDimensions
/-- Count ordinary classes separately in each of the ten row profiles. -/
theorem ordinaryClassCounts : ProfileData.printedOrdinaryClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.printedOrdinaryClasses
/-- Each profile attains its real defect ceiling at the zero phase. -/
theorem profileMaxima : ProfileData.printedRealMaxClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.printedRealMaxima
/-- Exhibit a matrix with a row translation and no column translation. -/
theorem oneSided : ProfileData.OneSided.printedOneSidedTranslationClaim :=
  LegendrePairs.Order25.FifthCensus.ProfileData.OneSided.printedOneSidedTranslation
open LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
  (printedCrossedPhysical)

/-- Identify the physical phase pages, their crossed fixed spaces and all twenty labels. -/
theorem physicalCrossed : printedCrossedPhysicalClaim :=
  printedCrossedPhysical
/-- Identify the Fourier classes, their defects and the maximum gap of 80. -/
theorem fourierClasses : Spectra.claim :=
  LegendrePairs.Order25.FifthCensus.Spectra.answer
/-- Real and rational dimensions use one fixed space and four simultaneous ones. -/
theorem berezinTransport : GapData.printedBerezinTransportClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedBerezinTransport
/-- The weighted operator, primary cycle count, marked bounds and unitary row identity. -/
theorem weightedPassage : GapData.printedWeightedPassageClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedWeightedPassage
/-- Recognize the Fourier spectrum on the identity-direction profile. -/
theorem plainSpectrum : Spectra.PlainSpectrum.printedPlainSpectrumClaim :=
  LegendrePairs.Order25.FifthCensus.Spectra.PlainSpectrum.printedPlainSpectrum
/-- The six plain orbit sizes are one, two, two, twenty, twenty and eighty. -/
theorem tableOrbitSizes : Spectra.TableABC.printedOrbitSizeClaim :=
  LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedOrbitSizes
/-- Both kernel orders are 25 for the first entry and five for the other entries. -/
theorem tableKernelSizes : Spectra.TableABC.printedProjectiveKernelClaim :=
  LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedProjectiveKernels
/-- The six real defects are all 96. -/
theorem tableRealDefects : Spectra.TableABC.printedRealDefectClaim :=
  LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRealDefects
/-- The rational defects in the same order are 96, 16, 16, 16, 16 and 20. -/
theorem tableRationalDefects : Spectra.TableABC.printedRationalDefectClaim :=
  LegendrePairs.Order25.FifthCensus.Spectra.TableABC.printedRationalDefects
/-- The plain Fourier spectrum occurs on exactly 125 phase classes. -/
theorem plainPageCount : GapData.printedPlainSpectralPageClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedPlainSpectralPageCount
/-- Off the Fourier polynomial, give the sharp gap of 48 and all its maximizers. -/
theorem offFourierMaximum : GapData.offFourierGap :=
  LegendrePairs.Order25.FifthCensus.GapSolution.offFourierGap
/-- Every matrix in row normal form has rational defect at least 16. -/
theorem rationalFloor : GapData.printedRowProfileRationalFloorClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedRowProfileRationalFloor
/-- Bound the plain off-Fourier real defect by 56 and its gap by 40. -/
theorem plainOffFourierBounds : GapData.printedPlainOffFourierBoundClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedPlainOffFourierBound
/-- The two exceptional matrices have equal angular characteristic polynomials at each embedding. -/
theorem exceptionalSpectrum : GapData.printedExceptionalSpectrumClaim :=
  LegendrePairs.Order25.FifthCensus.GapData.printedExceptionalSpectrum
end Order25Comparator
