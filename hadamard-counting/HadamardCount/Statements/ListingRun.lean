/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts

/-!
# Statements about row scans of the initialized listing program

The statement covers the full and pivot routes and refers to the machine configurations
from initialization.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Code.Search Instructions

/-- At a scan entry the stack holds a passing prefix strictly shorter than the searched height. -/
@[expose]
def ScanEntry {x : Instance} (r : Route x) (p : List ℕ) (c : Config) : Prop :=
  c.pc = startScan r.bodyAt ∧ SearchState r p c ∧
    prefixTestPasses r.E x.n x.D r.gram p = true ∧ p.length < r.rows

/-- Both addresses at which the concrete program starts a row scan. -/
@[expose]
def IsScanPC (c : Config) : Prop :=
  c.pc = startScan (fullSearchAt + Code.Search.fullStart.length) ∨
    c.pc = startScan (pivotSearchAt + Code.Search.pivotStart.length)

/-- The route after the first setup if the input passes the nonnegative diagonal test. -/
@[expose]
def initializedRoute (x : Instance) : Route x :=
  match x.elimination.plan with
  | none => .full
  | some P => .pivot P

/-- For route `r`, every scan before `haltTime` has a unique passing prefix with its full
direct child visit trace. Each passing prefix shorter than the searched height with
bounded radix codes has exactly one scan entry before `haltTime`. -/
@[expose]
def InitializedRowScans {x : Instance} (r : Route x) (haltTime : ℕ) : Prop :=
  let state := configAt listingProgram x.input
  (∀ j < haltTime, IsScanPC (state j) → ∃! p, ScanEntry r p (state j) ∧
    ∀ hj : p.length < r.rows,
      ListingRowScanAt x.input r.bodyAt x.n (r.stack + 2 * (p.length * x.n)) p.length
        r.E (r.gram ⟨p.length, hj⟩ ⟨p.length, hj⟩) (state j) (ScanTrace.ChildEntry r p)
        (fun z => SearchState r p z ∧ KeepsPrefix r p (state j) z)) ∧
  ∀ p, p.length < r.rows → (∀ w ∈ p, w < radix r.E ^ x.n) →
    prefixTestPasses r.E x.n x.D r.gram p = true →
    ∃! j, j < haltTime ∧ ScanEntry r p (state j)

end HadamardCount.Listing.Machine
