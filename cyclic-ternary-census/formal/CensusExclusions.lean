module

public import CensusRoots
public import EvenSingleRows
public import FactorRigidity
public import ScalarTimeNorm
public import TerminalCertificate
public import QuotientLagTests
public import QuotientLagSymmetry
public import CensusExamples

public section

namespace Census

theorem inertCriterionConformance : InertCriterion := inertCriterion

theorem inertCatalogueConformance : InertCatalogue := inertCatalogue

theorem fibreFiftyConformance : FibreFifty := fibreFifty

theorem fibreFiftySixConformance : FibreFiftySix := fibreFiftySix

theorem fiftyResiduesConformance : FiftyResidues := fiftyResidues

theorem permutationCongruenceConformance : PermutationCongruence := permutationCongruence

theorem quotientCharactersConformance : QuotientCharacters := quotientCharacters

theorem fiftyParityWitnessConformance : FiftyParityWitness := fiftyParityWitness

theorem terminalCharacterConformance : TerminalCharacter := terminalCharacter

theorem quotientLagObstructionsConformance : QuotientLagObstructions := quotientLagObstructions

theorem doubleWidthReductionConformance : DoubleWidthReduction := doubleWidthReduction

theorem scalarTimeNormConformance : TimeNorm.ScalarTimeIdentity := TimeNorm.scalarTimeNorm

theorem evenSingleConformance : EvenSingleExclusions := evenSingleExclusions

theorem factorConformance : TernaryFactor.FactorReconstruction := TernaryFactor.factorReconstruction

end Census
