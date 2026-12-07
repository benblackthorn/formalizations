/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount
public import HadamardCount.PartialHadamard.Count
public import HadamardCount.PartialHadamard.PowerHeight
public import HadamardCount.LatticePoints.WeaklyStable
public import HadamardCount.LatticePoints.CharacterApproximationBound
public import HadamardCount.LatticePoints.Density.Hessian
public import HadamardCount.Counting.Cyclotomic.Bound
public import HadamardCount.Counting.Applications.DesignIncidenceBound
public import HadamardCount.Counting.Applications.ConferenceAndDesigns
public import HadamardCount.Counting.Applications.Weighing
public import HadamardCount.Listing.Machine.Theorem
public import HadamardCount.Listing.Machine.Proof.ScanEntries
public import HadamardCount.PartialHadamard.DavisAsymptotics
public import HadamardCount.PartialHadamard.ExtensionAndSurvival
public import HadamardCount.Sharpness.SharpnessMain
public import HadamardCount.LatticePoints.BinomialBound

/-!
# The formalized results

Imports the modules that prove the formalized results: Definition 2.1, Lemma 2.2,
Proposition 2.3, Corollary 2.4, Theorems 3.1, 3.3 and 3.4, the counts of Section 3.3,
Proposition 4.1, Theorem 4.4, the change of normalization of Remark 4.5, Lemmas 4.2
and 4.3, and Theorem 5.1 on the listing machine. It also imports the module for the
initialized row scans of the listing program.
-/
