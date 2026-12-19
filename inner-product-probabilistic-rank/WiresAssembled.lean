module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorRobustBlockSpec

import OAITensorDiagonalDiskPanel
import OAITensorDiagonalDiskRouting
import OAITensorDiagonalGrammarStep
import OAITensorDiagonalHostSimulate
import OAITensorDiagonalPatchFinish
import OAITensorDiagonalPhaseA
import OAITensorDiagonalPhaseBOutput
import OAITensorDiagonalSeparatorConstruction
import OAITensorDiagonalSeparatorMeso
import OAITensorDiagonalSeparatorNumeric
import OAITensorTropicalCrossing
import OAITensorWireGeometryCrossing
import OAITensorWireGeometryKirsz

/-!
# The block obstruction for planar wires

Adapted from OpenAI Math, PadicLogarithms/Theorems.lean, lines 78–156,
revision d8a83e95f. Combine the relevant inputs directly here.
-/

namespace OAI.NumberTheory.Transcendence.Tensor
open Diagonal WireGeometry

public theorem BlockObstruction.assembled : BlockObstruction :=
  @Tropical.assemblyStepBlock
    PriceGeometry.assemblyStep MetricResults.assemblyStep
    (NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
      (@PatchImpliesCompression.assemblyStep
        (@HasPanelCert.assemblyStep HasNames.assemblyStep) HasOpenLift.assemblyStep
        SparseGenus.assemblyStep HasSeparator.assemblyStep)
      (@CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep
        (@HasMeso.assemblyStep Graded.Numeric.assemblyStep))
      Recut.assemblyStep)

end OAI.NumberTheory.Transcendence.Tensor
