module

public import PEBookResults
import PECapacity
import PECapacityRates
import PEQuarter
import PECodecMany
import PECodecManyConverse
import PECodecRandomBatch
import PEConsequences
import PECopySymbolEnd
import PEDensePoleWeights
import PEOneSlopeEnd
import PEOutput
import PESharpLevels

public section
noncomputable section

/-! # Statements selected for comparison -/

namespace PolylogExtractors.Verified

theorem length : Paper.length := Maximum.lengths

theorem denseWidths : Paper.denseWidths := Output.dense_widths

theorem cutWidths : Paper.cutWidths := @Output.cut_widths

theorem widths : Paper.widths := Output.widths

theorem quarter : Paper.quarter := Sample.quarter_boundary

theorem affineSource : Paper.affineSource := Results.affineSource

theorem observed : Paper.observed := @Question.single

theorem adaptive : Paper.adaptive := @Question.adaptive

theorem protocol : Paper.protocol := @Question.protocol

theorem eventRank : Paper.eventRank := @Question.rank

theorem affineTest : Paper.affineTest := @Question.affine

theorem circuitRank : Paper.circuitRank := Question.read_circuits

theorem profile : Paper.profile := Results.profile

theorem population : Paper.population := @JointCells.population_gap

theorem twoClasses : Paper.twoClasses := Proofs.split

theorem changes : Paper.changes := Headline.constructions

theorem prediction : Paper.prediction := Harvest.result

theorem hierarchy : Paper.hierarchy := Results.hierarchy

theorem cut : Paper.cut := Results.cut

theorem space : Paper.space := Results.space

theorem programs : Paper.programs := Results.programs

theorem rate : Paper.rate := Results.rate

theorem negligible : Paper.negligible := @Harvest.Scale.negligible

theorem seed : Paper.seed := Headline.seed

theorem reads : Paper.reads := staggered_reads

theorem slope : Paper.slope := Proofs.oneSlope

theorem product : Paper.product := @Results.product

theorem distinct : Paper.distinct := @Lift.distinct_profile

theorem advice : Paper.advice := Comparison.advice

theorem separation : Paper.separation := slopeSeparation

theorem alignment : Paper.alignment := graphAlignment

theorem tags : Paper.tags := maskTaggedProducts

theorem selector : Paper.selector := jointProjectionSelector

theorem expansion : Paper.expansion := Grid.expansion

theorem directions : Paper.directions := Results.directions

theorem moments : Paper.moments := @JointCells.Frame.Ready.law

theorem levels : Paper.levels := Bin.both_laws

theorem parity : Paper.parity := @Harvest.Parity.example_law

theorem lower : Paper.lower := @Shortfall.profile

theorem reverse : Paper.reverse := @Shortfall.other_order

theorem half : Paper.half := Recovery.criterion

theorem rounding : Paper.rounding := Results.rounding

theorem labels : Paper.labels := Proofs.labels

theorem margin : Paper.margin := Proofs.margin

theorem second : Paper.second := Expanded.Experiment.centered

theorem last : Paper.last := Tilt.lastBit

theorem reserved : Paper.reserved := Proofs.reserved

theorem density : Paper.density := Density.result.1

theorem rational : Paper.rational := @Coordinates.dense_lists

theorem column : Paper.column := Coordinates.column_bounds

theorem characterSum : Paper.characterSum := @Dense.Weil.character_sum

theorem characterSumComplex : Paper.characterSumComplex := @Dense.Weil.character_sum_complex

theorem shifts : Paper.shifts := Density.result.2

theorem curve : Paper.curve := ChangeCurve.attained

theorem extraBit : Paper.extraBit := ChangeCurve.half_attained

theorem exactHalf : Paper.exactHalf := @ChangeCurve.Case.half_converse

theorem coding : Paper.coding := SplitState.one_report

theorem feedback : Paper.feedback := SplitState.all_programs

theorem reportsBound : Paper.reportsBound := SplitState.manyConverse

theorem oneToMany : Paper.oneToMany := SplitState.oneToMany

theorem batch : Paper.batch := SplitState.randomBatch

theorem capacity : Paper.capacity := SplitState.margins

theorem capacityUpper : Paper.capacityUpper := SplitState.capacity_upper

theorem achievableRates : Paper.achievableRates := SplitState.achievable_rates

end PolylogExtractors.Verified
