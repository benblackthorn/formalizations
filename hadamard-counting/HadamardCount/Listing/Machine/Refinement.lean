/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
public import HadamardCount.Listing.Program.EliminationFuelQuota

/-!
# Refinement of the listing program

The runs for the individual phases compose to a run of the whole program. Its records
are the matrices of the functional model in order. The cost of each halt is included.
-/

public section

namespace HadamardCount.Listing.Machine

open Code

variable {x : Instance} {c : Config} {T S T' S' : ℕ}
variable {Q Q' : Config → Prop}

private theorem Within.finalSpace {k : ℕ} {c' : Config}
    (h : Within listingProgram x.input x.size c k T S c') :
    space x.input x.size c' ≤ S :=
  h.reach ▸ h.space_le k le_rfl

/-- A segment also meets any larger cost and space bounds. -/
theorem Segment.mono (h : Segment x c T S Q) (ht : T ≤ T') (hs : S ≤ S')
    (hq : ∀ c', Q c' → Q' c') : Segment x c T' S' Q' := by
  obtain ⟨k, c', h, hpost⟩ := h
  exact ⟨k, c', ⟨h.reach, h.defined, h.time_le.trans ht, fun j hj => (h.space_le j hj).trans hs⟩,
    hq c' hpost⟩

/-- Consecutive segments add costs and take the larger space bound. -/
theorem Segment.bind (h : Segment x c T S Q) (hS : S ≤ S')
    (next : ∀ c', Q c' → space x.input x.size c' ≤ S → Segment x c' T' S' Q') :
    Segment x c (T + T') S' Q' := by
  obtain ⟨k, c', h, hpost⟩ := h
  obtain ⟨j, c'', h', hpost'⟩ := next c' hpost h.finalSpace
  exact ⟨k + j, c'', (Within.mk h.reach h.defined h.time_le
    (fun i hi => (h.space_le i hi).trans hS)).trans h', hpost'⟩

/-- Each child subtree has the required run by induction on its remaining depth. -/
theorem trees (node : NodeTestContract) (scan : RowScanContract) (leaf : LeafCheckContract)
    (output : OutputContract) (search : SearchInductionContract) : ∀ d, TreeAt d := by
  have h := search node leaf output
  intro d
  induction d with
  | zero => exact h.1
  | succ d ih => exact h.2 d ih (scan d ih)

/-- Postcondition at the end of elimination, branching to pivot copy on `some P` or full setup. -/
@[expose] def EliminationExit (x : Instance) (out : Option (Plan x.t)) (c c' : Config) : Prop :=
  EliminationState x c' ∧ c'.current = c.current ∧ c'.records = c.records ∧
  match out with
  | none => c'.pc = fullSetupAt
  | some P => c'.pc = pivotCopyAt ∧ planCells.Holds P c'.mem

private theorem finish_rejection {k : ℕ} {initial last : Config}
    (h : space x.input x.size last ≤ eliminationSpaceLimit x)
    (he : EliminationState x last) (hc : last.current = initial.current)
    (hr : last.records = initial.records) (hp : last.pc = fullSetupAt) :
    Segment x last (k * eliminationCost x) (eliminationSpaceLimit x)
      (EliminationExit x none initial) :=
  ⟨0, last, ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _), by simp,
    fun j hj => by simpa [Nat.eq_zero_of_le_zero hj] using h⟩, he, hc, hr, hp⟩

/-- Equality of the optional plans at the quota gives equality at every larger fuel size. -/
theorem fuelErasure_of_quota (x : Instance) (e : OptionElimination x)
    (h : e.run = x.elimination.plan) : FuelErasureContract x e := by
  intro fuel hf
  have hs := (Elimination.proposeAndCertify_hasCost x.n x.b x.bc x.G).stable fuel hf
  rw [hs.1, h]
  change (Elimination.certifiedPlanAtBits x.n x.b x.G).plan = _
  rw [Elimination.certifiedPlanAtBits_plan, Elimination.runWithFuel_eq]

theorem elimination_run (contracts : EliminationContracts) (x : Instance) (c : Config)
    (hpc : c.pc = eliminationAt) (hsetup : FirstSetupState x c)
    (hspace : space x.input x.size c ≤ x.setup.space) :
    Segment x c x.elimination.bitTime (eliminationSpaceLimit x)
      (EliminationExit x x.elimination.plan c) := by
  let e := optionElimination x
  obtain ⟨hfuel, hinit, hselect, hgrid, hgj, hnum, hcert⟩ := contracts x
  change FuelErasureContract x e at hfuel
  change SelectionContract x e at hselect
  change ProposalGridContract x e at hgrid
  change GaussJordanContract x e at hgj
  change NumeratorsContract x e at hnum
  change CertificateContract x e at hcert
  have hplan : e.run = x.elimination.plan := by
    change e.run = (Elimination.certifiedPlanAtBits x.n x.b x.G).plan
    rw [hfuel _ le_rfl, Elimination.certifiedPlanAtBits_plan,
      Elimination.runWithFuel_eq]
  rw [← hplan]
  have htime : 6 * eliminationCost x ≤ x.elimination.bitTime := by
    dsimp [eliminationCost]; omega
  apply Segment.mono (T := 6 * eliminationCost x) _ htime le_rfl (fun _ h => h)
  let b := eliminationCost x
  change Segment x c (6 * b) (eliminationSpaceLimit x) _
  rw [show 6 * b = b + 5 * b by omega]
  refine (hinit c hpc hsetup hspace).bind le_rfl ?_
  rintro c₁ ⟨hs₁, hm₁, hc₁, hr₁, hp₁, -⟩ _
  rw [show 5 * b = b + 4 * b by omega]
  refine (hselect c₁ hp₁ hs₁ hm₁).bind le_rfl ?_
  intro c₂ h₂ sp₂
  rcases h₂ with ⟨hs₂, hm₂, hc₂, hr₂, h₂⟩
  cases hsel : e.select with
  | none =>
    simp only [hsel] at h₂
    simp only [OptionElimination.run, hsel, Option.bind_none]
    exact finish_rejection sp₂ hs₂ (hc₂.trans hc₁) (hr₂.trans hr₁) h₂
  | some rows =>
    simp only [hsel] at h₂
    rcases h₂ with ⟨hp₂, hrows₂, hbases⟩
    rw [show 4 * b = b + 3 * b by omega]
    refine (hgrid c₂ rows hp₂ hs₂ hm₂ hrows₂ hbases).bind le_rfl ?_
    rintro c₃ ⟨hs₃, hm₃, hc₃, hr₃, h₃⟩ sp₃
    cases hg : e.grid rows with
    | none =>
      simp only [hg] at h₃
      simp only [OptionElimination.run, hsel, Option.bind_some, hg, Option.bind_none]
      exact finish_rejection sp₃ hs₃ (hc₃.trans (hc₂.trans hc₁)) (hr₃.trans (hr₂.trans hr₁)) h₃
    | some A =>
      simp only [hg] at h₃
      rcases h₃ with ⟨hp₃, hrows₃, hgrid₃, har, hac, hcCol, hCells⟩
      rw [show 3 * b = b + 2 * b by omega]
      refine (hgj c₃ rows A hp₃ hs₃ hm₃ hrows₃ hgrid₃ har hac hcCol hCells).bind le_rfl ?_
      rintro c₄ ⟨hs₄, hm₄, hc₄, hr₄, h₄⟩ sp₄
      have hc₄' := hc₄.trans (hc₃.trans (hc₂.trans hc₁))
      have hr₄' := hr₄.trans (hr₃.trans (hr₂.trans hr₁))
      cases hy : e.gaussJordan rows.size A with
      | none =>
        simp only [hy] at h₄
        simp only [OptionElimination.run, hsel, Option.bind_some, hg, hy, Option.bind_none]
        exact finish_rejection sp₄ hs₄ hc₄' hr₄' h₄
      | some pair =>
        obtain ⟨Y, d⟩ := pair
        simp only [hy] at h₄
        rcases h₄ with ⟨hp₄, hrows₄, hgrid₄, hyr, hyc, hcols₄, hprev⟩
        rw [show 2 * b = b + b by omega]
        refine (hnum c₄ rows Y d hp₄ hs₄ hm₄ hrows₄ hgrid₄ hyr hyc hcols₄ hprev).bind le_rfl ?_
        rintro c₅ ⟨hs₅, hm₅, hc₅, hr₅, h₅⟩ sp₅
        cases hn : e.numerators rows Y d with
        | none =>
          simp only [hn] at h₅
          simp only [OptionElimination.run, hsel, Option.bind_some, hg, hy, hn, Option.bind_none]
          simpa only [one_mul] using
            (finish_rejection (k := 1) sp₅ hs₅ (hc₅.trans hc₄') (hr₅.trans hr₄') h₅)
        | some z =>
          simp only [hn] at h₅
          rcases h₅ with ⟨hp₅, hrows₅, hplan₅⟩
          simp only [OptionElimination.run, hsel, Option.bind_some, hg, hy, hn]
          apply (hcert c₅ z hp₅ hs₅ hm₅ hrows₅ hplan₅).mono le_rfl le_rfl
          rintro c₆ ⟨hs₆, -, hc₆, hr₆, h₆⟩
          refine ⟨hs₆, hc₆.trans (hc₅.trans hc₄'), hr₆.trans (hr₅.trans hr₄'), ?_⟩
          cases hval : e.certificate z <;> rw [hval] at h₆ <;> exact h₆



private def Done (records : List (List ℤ)) (c : Config) : Prop :=
  listingProgram[c.pc]? = some .halt ∧ c.current = [] ∧ c.records = records

private theorem run_search (setup : SecondSetupContract) (scan : RowScanContract)
    (leaf : LeafCheckContract) (output : OutputContract) (tree : ∀ d, TreeAt d)
    (root : SearchRootContract) (x : Instance) (r : Route x) (c : Config)
    (hpc : c.pc = r.setupAt) (hready : r.ready c) (hcur : c.current = [])
    (hrec : c.records = []) (hs : space x.input x.size c ≤ r.beforeSetupSpace) :
    let z := r.meter r.rows []
    ∃ T, T + 1 ≤ r.setup.spent + ((r.W + 1)^2 * z.spent + z.outputState.spent) ∧
      Segment x c T (r.baseSpace + (r.W + 1) * (10 + z.high) + z.outputState.high)
        (Done (z.outputState.outputState.map rowMajor).reverse) := by
  dsimp only
  obtain ⟨k, c', h, hpc', hready', hcur', hrec'⟩ := setup x r c hpc hready hs
  obtain ⟨T, htime, j, c'', h', hpost⟩ :=
    root scan leaf output tree x r c' hpc' hready' (hcur'.trans hcur) (hrec'.trans hrec)
      h.finalSpace
  refine ⟨r.setup.spent + T, by omega, k + j, c'', ?_, hpost⟩
  exact (Within.mk h.reach h.defined h.time_le (fun i hi => (h.space_le i hi).trans
    (by omega))).trans h'

private theorem full_meter (x : Instance) :
    let r := Route.full (x := x)
    let z := r.meter r.rows []
    let o := fullSearch x.n x.D (some x.E) x.G List.cons []
    z.outputState.outputState = o.outputState ∧
      r.setup.spent + ((r.W + 1)^2 * z.spent + z.outputState.spent) = o.time ∧
      r.setup.space + (r.W + 1) * (10 + z.high) + z.outputState.high = o.space := by
  simp only [Route.meter, Route.rows, fullSearch, Listing.Search.rows, Setup.prepare_radius,
    Setup.prepare_maxEntry]
  exact ⟨rfl, rfl, rfl⟩

private theorem pivot_meter (x : Instance) (P : Plan x.t) :
    let r : Route x := .pivot P
    let z := r.meter r.rows []
    let o := pivotSearch P x.D x.E x.b x.bc x.G List.cons []
    z.outputState.outputState = o.outputState ∧
      pivotCopyTime P.r x.W + (r.setup.spent + ((r.W + 1)^2 * z.spent + z.outputState.spent)) =
        o.time ∧
      pivotCopySpace P.r x.W + (r.setup.space + (r.W + 1) * (10 + z.high) + z.outputState.high) =
        o.space := by
  simp only [Route.meter, Route.rows, Route.gram, pivotSearch, packedPivotGram_eq, fullSearch,
    Listing.Search.rows, Setup.prepare_radius, Setup.prepare_maxEntry]
  exact ⟨rfl, by simp only [Nat.add_assoc]; rfl, by simp only [Nat.add_assoc]; rfl⟩

theorem firstSetup_halt :
    listingProgram[FirstSetup.halt firstSetupAt]? = some .halt :=
  firstSetup_placed.fetch (i := 40) rfl

private theorem finish {x : Instance} {k T S : ℕ} {c : Config} {l : List (List ℤ)}
    (h : Within listingProgram x.input x.size Config.init k T S c) (hc : Done l c)
    (ht : T + 1 + 3 * boundTerm x.B ≤ (program x.n x.D x.B x.G List.cons []).time)
    (hs : S ≤ (program x.n x.D x.B x.G List.cons []).space)
    (hr : l = ((program x.n x.D x.B x.G List.cons []).outputState.map rowMajor).reverse) :
    HaltsAt listingProgram x.input k ∧
      records listingProgram x.input k = ((program x.n x.D x.B x.G List.cons []).outputState.map
        rowMajor).reverse ∧
      time listingProgram x.input k + 3 * boundTerm x.B ≤
        (program x.n x.D x.B x.G List.cons []).time ∧
      peakSpace listingProgram x.input x.size k ≤ (program x.n x.D x.B x.G List.cons []).space := by
  obtain ⟨halt, cost, peak, recs⟩ := h.halts hc.1 hc.2.1
  exact ⟨halt, recs.trans (hc.2.2.trans hr), (Nat.add_le_add_right cost _).trans ht, peak.trans hs⟩

/-- The listing machine refines the functional program if each phase meets its contract. -/
theorem refines (first : FirstSetupContract) (elim : EliminationContracts)
    (copy : PivotCopyContract) (second : SecondSetupContract)
    (node : NodeTestContract) (scan : RowScanContract) (leaf : LeafCheckContract)
    (output : OutputContract) (search : SearchInductionContract) (root : SearchRootContract) :
    Refines listingProgram := by
  intro t n G D B
  let x : Instance := ⟨t, n, G, D, B⟩
  obtain ⟨T₁, ht₁, k₁, c₁, h₁, hp₁, hs₁, hc₁, hr₁⟩ := first x
  change ∃ k, HaltsAt listingProgram x.input k ∧
    records listingProgram x.input k =
      ((program x.n x.D x.B x.G List.cons []).outputState.map rowMajor).reverse ∧
    time listingProgram x.input k + 3 * boundTerm x.B ≤
      (program x.n x.D x.B x.G List.cons []).time ∧
    peakSpace listingProgram x.input x.size k ≤ (program x.n x.D x.B x.G List.cons []).space
  cases hd : nonnegative x.G with
  | false =>
    simp only [hd, Bool.false_eq_true, ite_false] at hp₁ ht₁
    refine ⟨k₁, finish h₁ ⟨by rw [hp₁]; exact firstSetup_halt, hc₁, hr₁⟩ ?_ ?_ ?_⟩ <;>
      rw [program_eq] <;> simp only [hd, Bool.false_eq_true, ite_false]
    · change _ ≤ x.setup.spent
      omega
    · rfl
    · rfl
  | true =>
    simp only [hd, ite_true] at hp₁ ht₁
    obtain ⟨k₂, c₂, h₂, hs₂, hc₂, hr₂, hp₂⟩ :=
      elimination_run elim x c₁ hp₁ hs₁ h₁.finalSpace
    have hc₂' := hc₂.trans hc₁
    have hr₂' := hr₂.trans hr₁
    have h₁₂ : Within listingProgram x.input x.size Config.init (k₁ + k₂)
        (T₁ + x.elimination.bitTime) (eliminationSpaceLimit x) c₂ :=
      (Within.mk h₁.reach h₁.defined h₁.time_le
        (fun j hj => (h₁.space_le j hj).trans (Nat.le_add_right _ _))).trans h₂
    have ht := trees node scan leaf output search
    cases hplan : x.elimination.plan with
    | none =>
      rw [hplan] at hp₂
      let r := Route.full (x := x)
      obtain ⟨T₃, hT₃, k₃, c₃, h₃, hdone⟩ :=
        run_search second scan leaf output ht root x r c₂ hp₂ ⟨hd, hs₂, trivial⟩ hc₂' hr₂'
          h₂.finalSpace
      obtain ⟨ho, htime, hspace⟩ := full_meter x
      have h₁₂₃ := (Within.mk h₁₂.reach h₁₂.defined h₁₂.time_le
        (fun j hj => (h₁₂.space_le j hj).trans (show eliminationSpaceLimit x ≤ _ by
          exact (Nat.le_add_right _ _).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))).trans h₃
      refine ⟨k₁ + k₂ + k₃, finish h₁₂₃ hdone ?_ ?_ ?_⟩ <;>
        rw [program_eq] <;> simp only [hd, ite_true, hplan]
      · change _ ≤ x.setup.spent + x.elimination.bitTime +
          (fullSearch x.n x.D (some x.E) x.G List.cons []).time
        have hT₃' : T₃ + 1 ≤ (fullSearch x.n x.D (some x.E) x.G List.cons []).time :=
          hT₃.trans_eq htime
        omega
      · change eliminationSpaceLimit x + r.setup.space +
          (r.W + 1) * (10 + (r.meter r.rows []).high) + (r.meter r.rows []).outputState.high ≤
          eliminationSpaceLimit x + (fullSearch x.n x.D (some x.E) x.G List.cons []).space
        rw [← hspace]
        exact le_of_eq (by ac_rfl)
      · exact congrArg (fun l => (l.map rowMajor).reverse) ho
    | some P =>
      rw [hplan] at hp₂
      obtain ⟨hp₂', hm₂⟩ := hp₂
      have hcert : P.Certified x.n x.G := Elimination.certifiedPlan_sound hplan
      let r : Route x := .pivot P
      obtain ⟨k₃, c₃, h₃, hp₃, hs₃, hm₃, hg₃, hc₃, hr₃⟩ :=
        copy x P c₂ hp₂' hcert hs₂ hm₂ h₂.finalSpace
      have h₁₂₃ := (Within.mk h₁₂.reach h₁₂.defined h₁₂.time_le
        (fun j hj => (h₁₂.space_le j hj).trans (Nat.le_add_right _ _))).trans h₃
      obtain ⟨T₄, hT₄, k₄, c₄, h₄, hdone⟩ :=
        run_search second scan leaf output ht root x r c₃ hp₃ ⟨hd, hs₃, hplan, hm₃, hg₃⟩
          (hc₃.trans hc₂') (hr₃.trans hr₂') h₃.finalSpace
      obtain ⟨ho, htime, hspace⟩ := pivot_meter x P
      have h₁₂₃₄ := (Within.mk h₁₂₃.reach h₁₂₃.defined h₁₂₃.time_le
        (fun j hj => (h₁₂₃.space_le j hj).trans (show r.beforeSetupSpace ≤ _ by
          exact (Nat.le_add_right _ _).trans
            ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))).trans h₄
      refine ⟨k₁ + k₂ + k₃ + k₄, finish h₁₂₃₄ hdone ?_ ?_ ?_⟩ <;>
        rw [program_eq] <;> simp only [hd, ite_true, hplan]
      · change _ ≤ x.setup.spent + x.elimination.bitTime +
          (pivotSearch P x.D x.E x.b x.bc x.G List.cons []).time
        have hT₄' : pivotCopyTime P.r x.W + (T₄ + 1) ≤
            (pivotSearch P x.D x.E x.b x.bc x.G List.cons []).time :=
          (Nat.add_le_add_left hT₄ _).trans_eq htime
        omega
      · change eliminationSpaceLimit x + pivotCopySpace P.r x.W + r.setup.space +
          (r.W + 1) * (10 + (r.meter r.rows []).high) + (r.meter r.rows []).outputState.high ≤
          eliminationSpaceLimit x + (pivotSearch P x.D x.E x.b x.bc x.G List.cons []).space
        rw [← hspace]
        exact le_of_eq (by ac_rfl)
      · exact congrArg (fun l => (l.map rowMajor).reverse) ho

end HadamardCount.Listing.Machine
