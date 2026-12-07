/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Proof.TraceScan
import HadamardCount.Listing.Machine.Refinement
import HadamardCount.Listing.Bareiss.SemidefinitePlan
import HadamardCount.Listing.Machine.Proof.TraceLeaf
import HadamardCount.Listing.Machine.Proof.SearchProof
import HadamardCount.Listing.Machine.Proof.FirstSetupProof
import HadamardCount.Listing.Machine.Proof.NodeTest
import HadamardCount.Listing.Machine.Proof.PivotCopyProof
import HadamardCount.Listing.Machine.Proof.SecondSetupProof
import HadamardCount.Listing.Machine.Theorem
import Mathlib.Data.List.Lex

/-!
# The method of the listing program

The row scan visits the bounded rows of the target squared norm. The pivot search
starts with the certified plan and writes each realization of the input Gram matrix
allowed by the input alphabet and entry bound exactly once.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions
open scoped BigOperators Function

private theorem lex_append {a b : List ℤ} (h : List.Lex (· < ·) a b)
    (hlen : a.length = b.length) (u v : ℤ) :
    List.Lex (· < ·) (a ++ [u]) (b ++ [v]) := by
  induction h with
  | nil => simp at hlen
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using hlen))

private theorem lex_last (l : List ℤ) {u v : ℤ} (h : u < v) :
    List.Lex (· < ·) (l ++ [u]) (l ++ [v]) := by
  induction l with
  | nil => exact .rel h
  | cons _ _ ih => exact .cons ih

private theorem decode_lex (E n : ℕ) {a b : ℕ} (hab : a < b) (hb : b < radix E ^ n) :
    List.Lex (· < ·) (List.ofFn (decodeRow E n a)).reverse
      (List.ofFn (decodeRow E n b)).reverse := by
  induction n generalizing a b with
  | zero => simp at hb; omega
  | succ n ih =>
    let R := radix E
    have hR : 0 < R := by simp [R, radix]
    have tail (k : ℕ) (j : Fin n) :
        decodeRow E (n + 1) k j.succ = decodeRow E n (k / R) j := by
      simp only [decodeRow, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ', R]
    have hdiv : b / R < R ^ n :=
      (Nat.div_lt_iff_lt_mul hR).mpr (by simpa only [pow_succ] using hb)
    have hle : a / R ≤ b / R := Nat.div_le_div_right hab.le
    simp only [List.ofFn_succ, List.reverse_cons, tail]
    rcases hle.lt_or_eq with hlt | he
    · exact lex_append (ih hlt hdiv) (by simp) _ _
    · rw [he]
      apply lex_last
      have hrem : a % R < b % R := by
        have ha := Nat.mod_add_div a R
        have hb' := Nat.mod_add_div b R
        rw [he] at ha
        omega
      simpa only [decodeRow, Fin.val_zero, pow_zero, Nat.div_one, sub_lt_sub_iff_right]
        using (Int.ofNat_lt.mpr hrem)

private theorem scan_filter (N : ℕ) (f : ℕ → Bool) (s : List ℕ) :
    scan (fun w acc => if f w then w :: acc else acc) N s =
      ((List.range N).filter f) ++ s := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    rw [scan, ih, List.range_succ, List.filter_append, List.append_assoc]
    cases h : f N <;> simp [h]

private theorem scannedRows_eq (E n : ℕ) (q : ℤ) :
    scannedRows E n q =
      (((List.range (radix E ^ n)).filter (fun w =>
        decide (Search.rowNormSq E n w = q))).reverse.map (decodeRow E n)) := by
  let f (w : ℕ) (acc : List ℕ) := w :: acc
  let g (w : ℕ) (acc : List (Fin n → ℤ)) := decodeRow E n w :: acc
  have map_scan (N : ℕ) (s : List ℕ) :
      scan (fun w acc => if Search.rowNormSq E n w = q then g w acc else acc)
          N (s.map (decodeRow E n)) =
        (scan (fun w acc => if Search.rowNormSq E n w = q then f w acc else acc)
          N s).map (decodeRow E n) := by
    induction N generalizing s with
    | zero => rfl
    | succ N ih =>
      simp only [scan]
      by_cases h : Search.rowNormSq E n N = q
      · simpa only [h, ite_true, f, g, List.map_cons] using ih (N :: s)
      · simpa only [h, ite_false] using ih s
  unfold scannedRows
  rw [(Search.scanRow_spec E g n 0 q []).1]
  change (Search.row E n q g []).reverse = _
  rw [Search.row_eq_filtered, RowScan.rowScan_eq]
  rw [show ([] : List (Fin n → ℤ)) = ([] : List ℕ).map (decodeRow E n) from rfl, map_scan]
  have hs : scan (fun w acc => if Search.rowNormSq E n w = q then f w acc else acc)
      (radix E ^ n) [] =
      (List.range (radix E ^ n)).filter (fun w => decide (Search.rowNormSq E n w = q)) := by
    simpa only [f, decide_eq_true_eq, List.append_nil] using
      (scan_filter (radix E ^ n) (fun w => decide (Search.rowNormSq E n w = q)) [])
  rw [hs, List.map_reverse]

/-- The functional row scan lists every row of the required squared norm in decreasing
lexicographic order, with the last coordinate compared first. -/
theorem rowScan_order : RowScanOrder := by
  intro E n q
  rw [scannedRows_eq]
  constructor
  · intro x
    simp only [List.mem_map, List.mem_reverse, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hq⟩, rfl⟩
      exact ⟨decodeRow_bounds E n w, hq⟩
    · rintro ⟨hb, hq⟩
      let w := encodeRow E n x hb
      refine ⟨w.val, ⟨w.isLt, ?_⟩, decode_encode x hb⟩
      change ∑ i, decodeRow E n w.val i ^ 2 = q
      rw [decode_encode x hb]
      exact hq
  · rw [List.pairwise_map, List.pairwise_reverse]
    apply (List.pairwise_lt_range.filter _).imp_of_mem
    intro a b ha hb hab
    have hb' := List.mem_range.mp (List.mem_of_mem_filter hb)
    exact decode_lex E n hab hb'

/-- At a passing prefix shorter than the search depth, the machine visits the rows of
the required squared norm and restores the prefix and cursor. -/
theorem listing_row_scan (x : Instance) (r : Route x) :
    ListingRowScan x.input r.bodyAt r.stack x.n r.E x.D r.gram
      (SearchState r) (ScanTrace.ChildEntry r) (KeepsPrefix r) := by
  intro p c hpc hf hp hj
  let d := r.rows - (p.length + 1)
  have htree : TreeAt d := trees nodeTest_contract rowScan_contract leaf_check_contract
    output_contract searchInduction d
  obtain ⟨k, c', htrace, hsteps, hfirst, hstate, hkeep, hret⟩ :=
    ScanTrace.scan_visits htree (by dsimp [d]; omega) hp hf hpc
  let q := Listing.Search.nextTarget r.gram p
  have hq : q = r.gram ⟨p.length, hj⟩ ⟨p.length, hj⟩ := by
    simp [q, Listing.Search.nextTarget, hj]
  rw [← hq]
  obtain ⟨hmem, horder⟩ := rowScan_order r.E x.n q
  refine ⟨k, _, c', htrace, hsteps, hfirst, hmem, horder.imp ?_, horder, hret, hstate, hkeep⟩
  intro a b hab he
  subst b
  exact (lt_irrefl _) hab

theorem ListingSteps.trans {I : ℕ → ℤ} {a b c : Config} {k l : ℕ}
    (h : ListingSteps I a k b) (h' : ListingSteps I b l c) :
    ListingSteps I a (k + l) c := by
  refine ⟨by rw [iterate_shift, h.1, h'.1], ?_⟩
  intro j hj
  by_cases hjk : j < k
  · exact h.2 j hjk
  · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
    rw [iterate_shift, h.1]
    exact h'.2 d (by omega)

theorem Within.listingSteps {x : Instance} {k T S : ℕ} {c c' : Config}
    (h : Within listingProgram x.input x.size c k T S c') : ListingSteps x.input c k c' :=
  ⟨h.reach, h.defined⟩

theorem ListingScanTrace.steps {I : ℕ → ℤ} {b n base depth : ℕ}
    {entered : (Fin n → ℤ) → Config → Prop} {c c' : Config} {k : ℕ} {rows : List (Fin n → ℤ)}
    (h : ListingScanTrace I b n base depth entered c k rows c') :
    ListingSteps I c k c' := by
  induction h with
  | localRun hstep _ _ => exact hstep
  | child _ _ hpush _ _ _ _ hbody _ _ _ hpop _ _ _ _ =>
    exact (hpush.trans hbody).trans hpop
  | append _ _ hu hv => exact hu.trans hv

private theorem ListingScanTrace.reaches {I : ℕ → ℤ} {b n base depth : ℕ}
    {entered : (Fin n → ℤ) → Config → Prop} {c c' : Config} {k : ℕ} {rows : List (Fin n → ℤ)}
    (h : ListingScanTrace I b n base depth entered c k rows c')
    {row : Fin n → ℤ} (hw : row ∈ rows) :
    ∃ k a, ListingSteps I c k a ∧ a.pc = Code.Search.testNode b ∧ entered row a := by
  induction h with
  | localRun _ _ _ => simp at hw
  | child _ _ hpush _ hpc _ hstate _ _ _ _ _ _ _ _ _ =>
    have he := List.mem_singleton.mp hw
    exact ⟨4, _, hpush, hpc, he ▸ hstate⟩
  | append h₁ _ hu hv =>
    rcases List.mem_append.mp hw with hw | hw
    · exact hu hw
    · obtain ⟨l, a, hl, hp, hf⟩ := hv hw
      exact ⟨_ + l, a, h₁.steps.trans hl, hp, hf⟩

/-- From the search entry, every passing prefix with valid row codes is reached at its
leaf or at the start of its row scan. -/
theorem passing_prefix_reached {x : Instance} {r : Route x} {c : Config}
    (hpc : c.pc = r.searchAt) (hready : r.readyToSearch c) (hcur : c.current = [])
    (p : List ℕ) (hcode : ∀ w ∈ p, w < radix r.E ^ x.n)
    (hp : prefixTestPasses r.E x.n x.D r.gram p = true) :
    ∃ k c', ListingSteps x.input c k c' ∧ SearchState r p c' ∧
      c'.pc = if p.length = r.rows then Code.Search.visitLeaf r.bodyAt
        else Code.Search.startScan r.bodyAt := by
  induction p with
  | nil =>
    obtain ⟨k, c', h, _, hs, hc', _, hp'⟩ := root_start_wp hpc hready
    have state := root_start_state hready hcur hs hc' (h.iterate ▸ h.agrees k le_rfl)
    refine ⟨k, c', ⟨h.iterate, h.defined⟩, state, ?_⟩
    simpa only [List.length_nil, eq_comm (a := 0)] using hp'
  | cons w p ih =>
    have hv : valid r.E x.n x.D r.gram (w :: p) := by
      have ht := hp
      rw [prefixTestPasses_eq] at ht
      exact of_decide_eq_true ht
    have hp' : prefixTestPasses r.E x.n x.D r.gram p = true := by
      rw [prefixTestPasses_eq]
      exact decide_eq_true (valid_drop hv 1)
    have hlt : p.length < r.rows := by
      have := hv.1
      simp only [List.length_cons] at this
      omega
    obtain ⟨a, u, hu, hfu, hpu⟩ := ih (fun v hv => hcode v (List.mem_cons_of_mem w hv)) hp'
    rw [ite_eq_right (Nat.ne_of_lt hlt)] at hpu
    let row := decodeRow r.E x.n w
    have hn := Listing.Search.accepted_rowNormSq hp
    have hnorm : ∑ j, row j ^ 2 = r.gram ⟨p.length, hlt⟩ ⟨p.length, hlt⟩ := by
      simpa only [Listing.Search.rowNormSq, Listing.Search.nextTarget, hlt, ↓reduceDIte]
        using hn
    obtain ⟨_, rows, z, htrace, _, _, hmem, _, _, _, _⟩ := listing_row_scan x r p u hpu hfu hp' hlt
    obtain ⟨b, v, hv', hpv, w', hw', hfv, hnew⟩ :=
      htrace.reaches ((hmem row).mpr ⟨decodeRow_bounds r.E x.n w, hnorm⟩)
    have he : w = w' := decodeRow_inj (hcode w List.mem_cons_self) hnew.2.1 hw'
    subst w'
    obtain ⟨k, y, hy, _, hfy, _, _, hpy⟩ := nodeTest_contract x r p w v hpv hfv hnew
    simp only [hp, ↓reduceIte] at hpy
    exact ⟨a + b + k, y, (hu.trans hv').trans hy.listingSteps, hfy, hpy⟩

private theorem pivot_leaf_at {x : Instance} (P : Plan x.t) (p : List ℕ) (c : Config)
    (hpc : c.pc = Code.Search.visitLeaf (Route.pivot P).bodyAt)
    (hf : SearchState (.pivot P) p c) (hlen : p.length = P.r)
    (hpass : prefixTestPasses (Route.pivot P).E x.n x.D (Route.pivot P).gram p = true) :
    ListingPivotLeafAt P x.D x.B x.G (compositionMatrix (Route.pivot P).E P.r x.n p) c := by
  let r : Route x := .pivot P
  let Q := compositionMatrix r.E P.r x.n p
  let A := P.candidate Q
  obtain ⟨k, c', h, _, ⟨hp, hf', _, hrec⟩, _⟩ :=
    visitLeaf_run leaf_check_contract output_contract hpc hf hlen hpass
  have hm : r.meter 0 p = ⟨Output.meteredWrite P x.D x.E x.bc x.G List.cons Q ⟨[], 0, 0⟩,
      charge r.rows x.n x.D p, stackFrameWords r.rows x.n x.D p⟩ := by
    simp only [r, Route.meter, Listing.Search.run, ite_eq_left hpass]
    rfl
  change c'.records =
      c.records ++ ((r.meter 0 p).outputState.outputState.map rowMajor).reverse at hrec
  rw [hm] at hrec
  have leafeq : Leaf.checked P x.D x.E x.G Q =
      if P.verify x.D (some x.E) x.G Q A then some A else none := by
    rw [Leaf.checked_eq]
    rfl
  refine ⟨TraceLeaf.first_leaf_rejection x P p c hpc hf hlen, k, c', h.listingSteps, hp,
    hf'.2.1.trans hf.2.1.symm, ?_, ?_⟩
  · intro he
    change P.verify x.D (some x.E) x.G Q A at he
    simpa [Output.meteredWrite, Output.write, leafeq, he] using hrec
  · intro he
    change ¬ P.verify x.D (some x.E) x.G Q A at he
    simpa [Output.meteredWrite, Output.write, leafeq, he] using hrec

/-- The plan of every integral positive semidefinite input of rank at most `n` passes the
machine's certificate check. The pivot search uses its rows and writes each realization
allowed by the input alphabet and entry bound exactly once. -/
theorem listing_realizable_plan : ListingPivotPlan planCells := by
  refine ⟨listing_rejects_inexact, ?_⟩
  intro t n G hG hrank
  obtain ⟨P, hplan, hcert, hr, hden, hcoeff, hA, _⟩ := realizable_plan t n G hG hrank
  refine ⟨P, hcert, hr, hden, hcoeff, hA, ?_⟩
  intro D B
  let x : Instance := ⟨t, n, G, D, B⟩
  let r : Route x := .pivot P
  have hnonneg : nonnegative x.G = true := (nonnegative_iff G).mpr fun i => by
    have h := hG.diag_nonneg (i := i)
    change (0 : ℝ) ≤ (G i i : ℝ) at h
    exact_mod_cast h
  change x.elimination.plan = some P at hplan
  obtain ⟨T₁, _, a, u, hu, hpcu, hsu, hcu, hru⟩ := firstSetup_contract x
  simp only [hnonneg, ↓reduceIte] at hpcu
  obtain ⟨b, v, hv, hsv, hcv, hrv, hcase⟩ := elimination_run elimination_contracts x u hpcu hsu
    (hu.reach ▸ hu.space_le a le_rfl)
  rw [hplan] at hcase
  obtain ⟨hpcv, hPv⟩ := hcase
  obtain ⟨c, w, hw, hpcw, hsw, hPw, hGw, hcw, hrw⟩ :=
    pivotCopy_contract x P v hpcv hcert hsv hPv (hv.reach ▸ hv.space_le b le_rfl)
  obtain ⟨d, y, hy, hpcy, hready, hcy, hry⟩ :=
    secondSetup_contract x r w hpcw ⟨hnonneg, hsw, hplan, hPw, hGw⟩
      (hw.reach ▸ hw.space_le c le_rfl)
  have untilCert := hu.listingSteps.trans hv.listingSteps
  have untilSearch := hw.listingSteps.trans hy.listingSteps
  have search := searchRoot rowScan_contract leaf_check_contract output_contract
    (trees nodeTest_contract rowScan_contract leaf_check_contract output_contract searchInduction)
  obtain ⟨_, _, k, z, hz, hhalt, hcur, _⟩ :=
    search x r y hpcy hready (((hcy.trans hcw).trans hcv).trans hcu)
      (((hry.trans hrw).trans hrv).trans hru) (hy.reach ▸ hy.space_le d le_rfl)
  have joined := (untilCert.trans untilSearch).trans hz.listingSteps
  have hreach : configAt listingProgram x.input (a + b + (c + d) + k) = z := joined.1
  have hf : HaltsAt listingProgram x.input (a + b + (c + d) + k) :=
    ⟨joined.2, by rw [hreach]; exact hhalt, by rw [hreach]; exact hcur⟩
  have refineRun := refines firstSetup_contract elimination_contracts pivotCopy_contract
    secondSetup_contract nodeTest_contract rowScan_contract leaf_check_contract output_contract
    searchInduction searchRoot
  obtain ⟨j, hj, hrec, _, _⟩ := refineRun t n G D B
  have hrec' : z.records = ((program n D B G List.cons []).outputState.map rowMajor).reverse := by
    rw [← hf.unique hj] at hrec
    exact hreach ▸ hrec
  refine ⟨a + b, c + d, k, v, y, z, untilCert, hpcv, hPv,
    untilSearch, hpcy, hready.1.2.2.2.1,
    hready.2.1, hready.1.2.2.2.2, ⟨hz.reach, hz.defined⟩, hf, ?_, ?_, ?_⟩
  · rw [hrec', List.nodup_reverse]
    exact (program_correct n D B G).1.map (rowMajor_injective t n)
  · have hmem := (program_correct n D B G).2
    intro l
    rw [hrec', List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨A, ha, e⟩ => ⟨A, (hmem A).mp ha, e.symm⟩,
      fun ⟨A, ha, e⟩ => ⟨A, (hmem A).mpr ha, e.symm⟩⟩

  · dsimp only
    intro p hmem
    obtain ⟨hlen, hcode, hvalid⟩ := mem_prefixes_iff.mp hmem
    have hpass : prefixTestPasses r.E x.n x.D r.gram p = true := by
      rw [prefixTestPasses_eq]
      exact decide_eq_true hvalid
    obtain ⟨m, z, hsteps, hfz, hpcz⟩ :=
      passing_prefix_reached (x := x) (r := r) hpcy hready
        (((hcy.trans hcw).trans hcv).trans hcu) p hcode hpass
    have hlen' : p.length = r.rows := hlen
    rw [ite_eq_left hlen'] at hpcz
    have hle : m ≤ k := by
      by_contra! h
      have he := hsteps.2 k h
      rw [hz.reach] at he
      exact he (by simp [step, hhalt, Instruction.exec])
    refine ⟨m, z, hle, hsteps, hpcz, ?_, ?_, ?_⟩
    · exact hfz.2.2.2.2.2.2.1.trans (congrArg (fun l : ℕ => (l : ℤ)) hlen)
    · intro a j
      have ha : a.val < p.length := hlen.symm ▸ a.isLt
      have h := hfz.2.2.2.2.2.2.2.2.2.2.2 a j ha
      exact h.trans (congrFun (congrFun (compositionMatrix_eq r.E P.r x.n p) a) j).symm
    · change ListingPivotLeafAt P x.D x.B x.G (compositionMatrix r.E P.r x.n p) z
      exact pivot_leaf_at (x := x) P p z hpcz hfz hlen hpass

end HadamardCount.Listing.Machine
