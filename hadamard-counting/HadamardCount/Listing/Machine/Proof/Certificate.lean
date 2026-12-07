/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Proof.CertificateModel
import HadamardCount.Listing.Machine.Proof.EliminationSetup
import HadamardCount.Listing.Machine.Input

/-!
# The certificate check of the listing program

The machine checks the pivot rows and the certificate equations. It stores the terms of each
equation in pivot order and checks the suffix sums from the last term to the first.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Reg
open scoped BigOperators

namespace Certificate

/-- Simplify the listed operands and prove their range conditions. -/
local macro "cert_fits" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine inRange_with_static_upper fun _ => ?_
    simp (disch := first | assumption | decide | omega) only [
       inRange_cons, inRange_nil, Operand.ints_memory, Operand.ints_const,
       Operand.ints_input, Operand.val_memory, Operand.val_const, Operand.val_input,
       Address.ints_two, Function.update_self, Function.update_of_ne,
       List.cons_append, List.nil_append, List.singleton_append, and_true, true_and,
       workX, workY, workZ, workA, workC, tableRow, tableColumn, tableOffset, rank,
       denominator, positiveCap, negativeCap, pivotRowsBase, coefficientsBase, termsBase,
       scaledGramEntry, gramEntry, certificateSum, eliminationRejectAt, accept, elimination_label,
       Code.Elimination.rejected, Code.Elimination.accepted, Code.Elimination.nextDistinctPair,
       Code.Elimination.startGramCertificate, Code.Elimination.certificateTerm,
       Code.Elimination.startTermSum, Code.Elimination.addTerm,
       Code.Elimination.checkCertificateCell, Nat.reduceAdd, Nat.cast_ofNat, $ts,*]
    <;> split_ands
    <;> omega))

local macro "cert_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | rfl
    | (simp (disch := first | assumption | decide | omega) only [Comparison.holds,
        Function.update_self, Function.update_of_ne, Operand.val_memory, Operand.val_const,
        Operand.val_input, decide_eq_true_eq, decide_eq_false_iff_not, $ts,*] <;> omega))

local macro "cert_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only [Config.write,
    Operand.val_memory, Operand.val_const, Operand.val_input, Function.update_self,
    Function.update_of_ne, Function.update_idem, Address.val_two, Address.val_one, Address.val,
    Option.elim, add_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    decide_eq_true_eq, $ts,*])

local macro "cert_assign" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.assign (fetch_at $idx (by decide))
      (by cert_fits [$ts,*]) (write_register (by decide)) ?_
    try cert_norm [$ts,*]))

local macro "cert_compute" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.compute (fetch_at $idx (by decide)) rfl
      (by cert_fits [$ts,*]) (write_register (by decide)) ?_
    try cert_norm [$ts,*]))

local macro "cert_yes" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.jumpIf_pos (fetch_at $idx (by decide))
      (by cert_cond [$ts,*]) (by cert_fits [$ts,*]) ?_
    try cert_norm [$ts,*]))

local macro "cert_no" idx:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.jumpIf_neg (fetch_at $idx (by decide))
      (by cert_cond [$ts,*]) (by cert_fits [$ts,*]) ?_
    try cert_norm [$ts,*]))

local macro "cert_load" idx:num "(" a:term ")" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.load (a := $a) (fetch_at $idx (by decide))
      (by cert_norm [$ts,*]) (by cert_fits [$ts,*]) (write_register (by decide)) ?_
    try cert_norm [$ts,*]))

local macro "cert_input" idx:num "(" a:term ")"
    "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Wp.loadInput (a := $a) (fetch_at $idx (by decide))
      (by cert_norm [$ts,*]) (by cert_fits [$ts,*]) (write_register (by decide)) ?_
    try cert_norm [$ts,*]))

/-! ## One certificate equation -/

private theorem row_major_lt {r s : ℕ} (i : Fin r) (j : Fin s) :
    i.val * s + j.val < r * s := by
  have h := Nat.mul_le_mul_right s (show i.val + 1 ≤ r from i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h
  have := j.isLt
  omega

private theorem gram_address (x : Instance) (i j : Fin x.t) :
    (4 + i.val * x.t + j.val : ℕ) ≤ (magnitude x : ℤ) := by
  have h := row_major_lt i j
  have hm : (4 + i.val * x.t + j.val : ℕ) ≤ candidateStart x.t x.n + 1024 := by
    unfold candidateStart
    simp only [Nat.mul_assoc]
    omega
  exact_mod_cast hm.trans (index_bound x)

private theorem coefficient_address {x : Instance} {P : Plan x.t} (hw : PlanBounds x P)
    (i : Fin x.t) (a : Fin P.r) :
    (coefficientArrayStart x + (P.r * i.val + a.val) : ℕ) ≤ (magnitude x : ℤ) := by
  have h := row_major_lt i a
  have htr := Nat.mul_le_mul_left x.t hw.short
  have hm : coefficientArrayStart x + (P.r * i.val + a.val) ≤ candidateStart x.t x.n + 1024 := by
    unfold candidateStart coefficientArrayStart
    rw [Nat.mul_comm P.r i.val]
    simp only [Nat.mul_assoc]
    omega
  exact_mod_cast hm.trans (index_bound x)

private theorem term_address {x : Instance} {a : ℕ} (ha : a ≤ x.t) :
    (termBase x + a : ℕ) ≤ (magnitude x : ℤ) := by
  have hm : termBase x + a ≤ candidateStart x.t x.n + 1024 := by
    unfold candidateStart termBase
    simp only [Nat.mul_assoc]
    omega
  exact_mod_cast hm.trans (index_bound x)

private def HoldsTerms (x : Instance) (P : Plan x.t) (i j : Fin x.t)
    (k : ℕ) (c : Config) : Prop :=
  ∀ a : Fin P.r, a.val < k → c.mem (termBase x + a.val) = term (x := x) P i j a

private theorem term_mem_register_ne (x : Instance) (a : ℕ) {r : ℕ} (hr : r ∈ registers) :
    termBase x + a ≠ r := by have := registers_below x r hr; omega

private theorem term_write {x : Instance} {a : ℕ} (ha : a < x.t) :
    termBase x + a ∈ cells x :=
  Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem term_step {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (a : Fin P.r)
    (hp : c.pc = Code.Elimination.certificateTerm eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) (hij : PairAt i.val j.val c)
    (ha : IndexAt workA a.val c) (hm : HoldsTerms x P i j a.val c) :
    Run x c fun k c' => k ≤ 14 ∧
      Exit (if a.val + 1 < P.r then Code.Elimination.certificateTerm eliminationAt
        else Code.Elimination.startTermSum eliminationAt)
        ((term (x := x) P i j a).natAbs ≤ coefficientCap x)
        (fun c' => PairAt i.val j.val c' ∧ IndexAt workA (a.val + 1) c' ∧
          c'.mem scaledGramEntry = c.mem scaledGramEntry ∧
          HoldsTerms x P i j (a.val + 1) c') c' := by
  obtain ⟨hi, hj⟩ := hij
  change c.mem tableRow = (i.val : ℤ) at hi
  change c.mem tableColumn = (j.val : ℤ) at hj
  change c.mem workA = (a.val : ℤ) at ha
  have h0 : x.input 0 = (x.t : ℤ) := inputArray_height x.n x.D x.B x.G
  have ⟨hwidth, _⟩ := dimension_fits x
  have his := i.isLt
  have hjs := j.isLt
  have has := a.isLt
  have hrs := hw.short
  have hps := (P.row a).isLt
  have hco := coefficient_address hw i a
  have hga := gram_address x (P.row a) j
  have hta := term_address (x := x) (a.isLt.le.trans hw.short)
  have htb := term_address (x := x) (a := 0) (Nat.zero_le _)
  have hpa : (eliminationStart x.n + a.val : ℕ) ≤ (magnitude x : ℤ) :=
    by exact_mod_cast (pivot_row_address x (a.isLt.le.trans hw.short)).trans (index_bound x)
  have hcw := small_wide (hw.coeff i a)
  have hgw := small_wide (gramEntry_le_coefficientCap x (P.row a) j)
  have htw := product_wide (hw.coeff i a) (gramEntry_le_coefficientCap x (P.row a) j)
  have hcap := wide_cap x
  have hpositive : -(coefficientCap x : ℤ) ≤ x.G (P.row a) j ∧
      x.G (P.row a) j ≤ coefficientCap x := small_iff.mp (gramEntry_le_coefficientCap x (P.row a) j)
  have hinput := inputArray_gram x.n x.D x.B x.G (P.row a) j
  have hoff : (i.val : ℤ) * P.r + a.val = ((P.r * i.val + a.val : ℕ) : ℤ) := by
    push_cast
    ring
  have htermsNe : ∀ r < 132, r ≠ termBase x + a.val := by
    intro r hr
    unfold termBase eliminationStart
    omega
  have hrowNe : ∀ r < 132, eliminationStart x.n + a.val ≠ r := by
    intro r hr
    unfold eliminationStart
    omega
  have hcoeffNe : coefficientArrayStart x + (P.r * i.val + a.val) ≠ tableOffset := by
    unfold coefficientArrayStart eliminationStart
    change 132 + _ + _ + _ + _ ≠ 79
    omega
  have ha' : (a.val : ℤ) + 1 = ((a.val + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [← pc_eq hp]
  cert_compute 191 [hi, h.rank]
  cert_compute 192 [ha]
  cert_load 193 (coefficientArrayStart x + (P.r * i.val + a.val)) [h.coeffBase, hoff, h.coeff i a,
    Function.update_of_ne hcoeffNe, Nat.cast_add]
  cert_load 194 (eliminationStart x.n + a.val) [h.rowBase, ha, h.row a, Nat.cast_add,
    Function.update_of_ne (hrowNe tableOffset (by decide)),
    Function.update_of_ne (hrowNe workC (by decide))]
  cert_compute 195 [h0]
  cert_input 196 (4 + (P.row a).val * x.t + j.val) [hj, hinput, Nat.cast_add, Nat.cast_mul]
  cert_no 197 [h.pos]
  cert_no 198 [h.neg]
  cert_compute 199 []
  by_cases hhi : (coefficientCap x : ℤ) < term (x := x) P i j a
  · cert_yes 200 [h.pos]
    exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).2) hhi, rfl⟩⟩
  · cert_no 200 [h.pos]
    by_cases hlo : term (x := x) P i j a < -(coefficientCap x : ℤ)
    · cert_yes 201 [h.neg]
      exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).1) hlo, rfl⟩⟩
    · cert_no 201 [h.neg]
      have hok : (term (x := x) P i j a).natAbs ≤ coefficientCap x :=
        small_iff.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
      refine Wp.store (a := termBase x + a.val) (fetch_at 202 (by decide))
        (by cert_norm [h.termBase, ha, Nat.cast_add]) (by cert_fits [h.termBase, ha, Nat.cast_add])
        (term_write (a.isLt.trans_le hw.short)) ?_
      cert_norm []
      cert_compute 203 [ha, Function.update_of_ne (htermsNe workA (by decide)), ha']
      refine Wp.jumpIf (fetch_at 204 (by decide))
        (by cert_fits [h.rank, Function.update_of_ne (htermsNe rank (by decide))]) ?_
      refine Wp.done ⟨by decide, Or.inl ⟨hok, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
      · have hp' : ((a.val + 1 : ℕ) : ℤ) < P.r ↔ a.val + 1 < P.r := by omega
        cert_norm [Comparison.holds, h.rank, Function.update_of_ne (htermsNe rank (by decide)), hp']
      · cert_norm [IndexAt, hi, Function.update_of_ne (htermsNe tableRow (by decide))]
      · cert_norm [IndexAt, hj, Function.update_of_ne (htermsNe tableColumn (by decide))]
      · cert_norm [IndexAt]
      · cert_norm [Function.update_of_ne (htermsNe scaledGramEntry (by decide))]
      · intro q hq
        by_cases e : q = a
        · subst q
          cert_norm [Function.update_of_ne (term_mem_register_ne x _
            (show workA ∈ registers by decide))]
        · have hne : termBase x + q.val ≠ termBase x + a.val := fun h' =>
            e (Fin.ext (Nat.add_left_cancel h'))
          have hold := hm q (by have := q.isLt; omega)
          have hn : ∀ r ∈ registers, termBase x + q.val ≠ r :=
            fun _ hr => term_mem_register_ne x q.val hr
          cert_norm [Function.update_of_ne (hn workA (by decide)),
            Function.update_of_ne (hn workX (by decide)),
            Function.update_of_ne (hn tableOffset (by decide)),
            Function.update_of_ne (hn workC (by decide)),
            Function.update_of_ne (hn gramEntry (by decide)),
            Function.update_of_ne (hn workZ (by decide)), Function.update_of_ne hne, hold]

private theorem sum_step {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (a : Fin P.r)
    (hp : c.pc = Code.Elimination.addTerm eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) (hij : PairAt i.val j.val c)
    (ha : IndexAt workA (a.val + 1) c) (hm : HoldsTerms x P i j P.r c)
    (hterms : ∀ q : Fin P.r, (term (x := x) P i j q).natAbs ≤ coefficientCap x)
    (hacc : c.mem certificateSum = suffix (terms (x := x) P i j) (a.val + 1))
    (hs : (c.mem certificateSum).natAbs ≤ coefficientCap x) :
    Run x c fun k c' => k ≤ 6 ∧
      Exit (if 0 < a.val then Code.Elimination.addTerm eliminationAt
        else Code.Elimination.checkCertificateCell eliminationAt)
        ((suffix (terms (x := x) P i j) a.val).natAbs ≤ coefficientCap x)
        (fun c' => PairAt i.val j.val c' ∧ IndexAt workA a.val c' ∧
          c'.mem scaledGramEntry = c.mem scaledGramEntry ∧ HoldsTerms x P i j P.r c' ∧
          c'.mem certificateSum = suffix (terms (x := x) P i j) a.val) c' := by
  obtain ⟨hi, hj⟩ := hij
  change c.mem tableRow = (i.val : ℤ) at hi
  change c.mem tableColumn = (j.val : ℤ) at hj
  change c.mem workA = ((a.val + 1 : ℕ) : ℤ) at ha
  have ha' : ((a.val + 1 : ℕ) : ℤ) - 1 = (a.val : ℤ) := by push_cast; ring
  have ⟨hwidth, _⟩ := dimension_fits x
  have hta := term_address (x := x) (a.isLt.le.trans hw.short)
  have hts := term_address (x := x) (a := 0) (Nat.zero_le _)
  have hread := hm a a.isLt
  have hacc' := small_wide (x := x) hs
  simp only [certificateSum] at hacc'
  have ht' := small_wide (x := x) (hterms a)
  have hcap := wide_cap x
  have hstep : term (x := x) P i j a + c.mem certificateSum =
      suffix (terms (x := x) P i j) a.val := by rw [hacc, suffix_step P i j a]
  have hsum := sum_wide (hterms a) hs
  rw [hstep] at hsum
  have haj := a.isLt
  have hr := hw.short
  have htne := term_mem_register_ne x a.val (show workA ∈ registers by decide)
  rw [← pc_eq hp]
  cert_compute 207 [ha, ha']
  cert_load 208 (termBase x + a.val) [h.termBase, Function.update_of_ne htne, hread, Nat.cast_add]
  cert_compute 209 [hstep]
  by_cases hhi : (coefficientCap x : ℤ) < suffix (terms (x := x) P i j) a.val
  · cert_yes 210 [h.pos]
    exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).2) hhi, rfl⟩⟩
  · cert_no 210 [h.pos]
    by_cases hlo : suffix (terms (x := x) P i j) a.val < -(coefficientCap x : ℤ)
    · cert_yes 211 [h.neg]
      exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).1) hlo, rfl⟩⟩
    · cert_no 211 [h.neg]
      have hok : (suffix (terms (x := x) P i j) a.val).natAbs ≤ coefficientCap x :=
        small_iff.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
      refine Wp.jumpIf (fetch_at 212 (by decide)) (by cert_fits []) ?_
      refine Wp.done ⟨by decide, Or.inl ⟨hok, ?_, ?_⟩⟩
      · simp [Comparison.holds]
      · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · cert_norm [IndexAt, hi]
        · cert_norm [IndexAt, hj]
        · cert_norm [IndexAt]
        · cert_norm []
        · intro q hq
          cert_norm [
            Function.update_of_ne (term_mem_register_ne x q.val (show workA ∈ registers by decide)),
            Function.update_of_ne (term_mem_register_ne x q.val (show workZ ∈ registers by decide)),
            Function.update_of_ne
              (term_mem_register_ne x q.val (show certificateSum ∈ registers by decide)),
            hm q hq]
        · rfl

private theorem start_sum {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (hp : c.pc = Code.Elimination.startTermSum eliminationAt)
    (hw : PlanBounds x P) (hij : PairAt i.val j.val c)
    (ha : IndexAt workA P.r c) (hm : HoldsTerms x P i j P.r c) :
    Run x c fun k c' => k = 2 ∧
      c'.pc = (if P.r = 0 then Code.Elimination.checkCertificateCell eliminationAt
        else Code.Elimination.addTerm eliminationAt) ∧
      PairAt i.val j.val c' ∧ IndexAt workA P.r c' ∧
      c'.mem scaledGramEntry = c.mem scaledGramEntry ∧ HoldsTerms x P i j P.r c' ∧
      c'.mem certificateSum = suffix (terms (x := x) P i j) P.r := by
  obtain ⟨hi, hj⟩ := hij
  change c.mem tableRow = (i.val : ℤ) at hi
  change c.mem tableColumn = (j.val : ℤ) at hj
  change c.mem workA = (P.r : ℤ) at ha
  have ⟨ht, _⟩ := dimension_fits x
  have hr := hw.short
  rw [← pc_eq hp]
  cert_assign 205 []
  refine Wp.jumpIf (fetch_at 206 (by decide)) (by cert_fits [ha]) ?_
  refine Wp.done ⟨rfl, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · cert_norm [Comparison.holds, ha, Int.natCast_eq_zero]
  · cert_norm [IndexAt, hi]
  · cert_norm [IndexAt, hj]
  · cert_norm [IndexAt, ha]
  · rfl
  · intro q hq
    cert_norm [
      Function.update_of_ne
        (term_mem_register_ne x q.val (show certificateSum ∈ registers by decide)),
      hm q hq]
  · exact (suffix_last P i j).symm

private theorem sum_loop {x : Instance} {P : Plan x.t} (i j : Fin x.t)
    (hw : PlanBounds x P)
    (hterms : ∀ q : Fin P.r, (term (x := x) P i j q).natAbs ≤ coefficientCap x)
    (n : ℕ) :
    ∀ {c : Config}, n ≤ P.r →
      c.pc = (if n = 0 then Code.Elimination.checkCertificateCell eliminationAt
        else Code.Elimination.addTerm eliminationAt) →
      Fixed x P c → PairAt i.val j.val c → IndexAt workA n c →
      HoldsTerms x P i j P.r c →
      c.mem certificateSum = suffix (terms (x := x) P i j) n →
      (c.mem certificateSum).natAbs ≤ coefficientCap x →
      Run x c fun k c' => k ≤ 6 * n ∧
        Exit (Code.Elimination.checkCertificateCell eliminationAt)
          (∀ q < n, (suffix (terms (x := x) P i j) q).natAbs ≤ coefficientCap x)
          (fun c' => PairAt i.val j.val c' ∧ c'.mem scaledGramEntry = c.mem scaledGramEntry ∧
            c'.mem certificateSum = suffix (terms (x := x) P i j) 0) c' := by
  induction n with
  | zero =>
    intro c hn hp h hij ha hm hacc hs
    exact Wp.done ⟨by omega, Or.inl ⟨fun _ hlt => (Nat.not_lt_zero _ hlt).elim,
      by simpa using hp, hij, rfl, hacc⟩⟩
  | succ n ih =>
    intro c hn hp h hij ha hm hacc hs
    let a : Fin P.r := ⟨n, hn⟩
    have hp' : c.pc = Code.Elimination.addTerm eliminationAt := by simpa using hp
    refine Wp.bind (run_agrees (sum_step i j a hp' h hw hij ha hm hterms hacc hs)) ?_
    intro k c' ⟨⟨hk, hx⟩, kept⟩
    rcases hx with ⟨hs', hpc, hij', ha', hscale, hm', hacc'⟩ | ⟨hf, hpc⟩
    · have hpc' : c'.pc = (if n = 0 then Code.Elimination.checkCertificateCell eliminationAt
          else Code.Elimination.addTerm eliminationAt) := by
        by_cases h0 : n = 0
        · simpa [a, h0] using hpc
        · simpa [a, h0, Nat.pos_of_ne_zero h0] using hpc
      refine Wp.mono (ih (by omega) hpc' (h.move hw.short kept) hij' ha' hm' hacc'
        (hacc' ▸ hs')) ?_
      intro k' c'' ⟨hk', hx'⟩
      refine ⟨by omega, ?_⟩
      rcases hx' with ⟨ht, hp'', hi'', hsc, hsu⟩ | ⟨hf, hp''⟩
      · refine Or.inl ⟨?_, hp'', hi'', hsc.trans hscale, hsu⟩
        intro q hq
        by_cases hqn : q < n
        · exact ht q hqn
        · have eq : q = n := by omega
          exact eq ▸ hs'
      · exact Or.inr ⟨fun ok => hf (fun q hq => ok q (by omega)), hp''⟩
    · exact Wp.done ⟨by omega, Or.inr ⟨fun ok => hf (ok n (by omega)), hpc⟩⟩

private theorem term_loop {x : Instance} {P : Plan x.t} (i j : Fin x.t)
    (hw : PlanBounds x P) (n : ℕ) :
    ∀ (a : ℕ) {c : Config}, a + n = P.r →
      c.pc = (if a < P.r then Code.Elimination.certificateTerm eliminationAt
        else Code.Elimination.startTermSum eliminationAt) →
      Fixed x P c → PairAt i.val j.val c → IndexAt workA a c →
      HoldsTerms x P i j a c →
      Run x c fun k c' => k ≤ 14 * n ∧
        Exit (Code.Elimination.startTermSum eliminationAt)
          (∀ q : Fin P.r, a ≤ q.val → (term (x := x) P i j q).natAbs ≤ coefficientCap x)
          (fun c' => PairAt i.val j.val c' ∧ IndexAt workA P.r c' ∧
            c'.mem scaledGramEntry = c.mem scaledGramEntry ∧ HoldsTerms x P i j P.r c') c' := by
  induction n with
  | zero =>
    intro a c hn hp h hij ha hm
    have eq : a = P.r := by omega
    subst a
    exact Wp.done ⟨by omega, Or.inl ⟨fun q hq => (not_le_of_gt q.isLt hq).elim,
      by simpa using hp, hij, ha, rfl, hm⟩⟩
  | succ n ih =>
    intro a c hn hp h hij ha hm
    have hlt : a < P.r := by omega
    let q : Fin P.r := ⟨a, hlt⟩
    rw [ite_eq_left hlt] at hp
    refine Wp.bind (run_agrees (term_step i j q hp h hw hij ha hm)) ?_
    intro k c' ⟨⟨hk, he⟩, kept⟩
    rcases he with ⟨ht, hp', hij', ha', hsc, hm'⟩ | ⟨hf, hp'⟩
    · refine Wp.mono (ih (a + 1) (by omega) hp' (h.move hw.short kept) hij' ha' hm') ?_
      intro k' c'' ⟨hk', he'⟩
      refine ⟨by omega, ?_⟩
      rcases he' with ⟨ht', hp'', hij'', ha'', hsc', hm''⟩ | ⟨hf', hp''⟩
      · refine Or.inl ⟨?_, hp'', hij'', ha'', hsc'.trans hsc, hm''⟩
        intro q' hq'
        by_cases heq : q'.val = a
        · have : q' = q := Fin.ext heq
          exact this ▸ ht
        · exact ht' q' (by omega)
      · exact Or.inr ⟨fun ok => hf' (fun q hq => ok q (by omega)), hp''⟩
    · exact Wp.done ⟨by omega, Or.inr ⟨fun ok => hf (ok q le_rfl), hp'⟩⟩

private theorem start_cell {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (hp : c.pc = Code.Elimination.certificateCell eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) (hij : PairAt i.val j.val c) :
    Run x c fun k c' => k ≤ 9 ∧
      Exit (if 0 < P.r then Code.Elimination.certificateTerm eliminationAt
        else Code.Elimination.startTermSum eliminationAt)
        ((P.den * x.G i j).natAbs ≤ coefficientCap x)
        (fun c' => PairAt i.val j.val c' ∧ IndexAt workA 0 c' ∧
          c'.mem scaledGramEntry = P.den * x.G i j) c' := by
  obtain ⟨hi, hj⟩ := hij
  change c.mem tableRow = (i.val : ℤ) at hi
  change c.mem tableColumn = (j.val : ℤ) at hj
  have h0 : x.input 0 = (x.t : ℤ) := inputArray_height x.n x.D x.B x.G
  have hinput := inputArray_gram x.n x.D x.B x.G i j
  have ⟨ht, _⟩ := dimension_fits x
  have hi' := i.isLt
  have hj' := j.isLt
  have hr := hw.short
  have haddr := gram_address x i j
  have hG := small_wide (gramEntry_le_coefficientCap x i j)
  have hG' := small_iff.mp (gramEntry_le_coefficientCap x i j)
  have hden := small_wide hw.den
  have hlhs := product_wide hw.den (gramEntry_le_coefficientCap x i j)
  have hcap := wide_cap x
  rw [← pc_eq hp]
  cert_compute 182 [hi, h0]
  cert_input 183 (4 + i.val * x.t + j.val) [hj, hinput, Nat.cast_add, Nat.cast_mul]
  cert_no 184 [h.pos]
  cert_no 185 [h.neg]
  cert_compute 186 [h.den]
  by_cases hhi : (coefficientCap x : ℤ) < P.den * x.G i j
  · cert_yes 187 [h.pos]
    exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).2) hhi, rfl⟩⟩
  · cert_no 187 [h.pos]
    by_cases hlo : P.den * x.G i j < -(coefficientCap x : ℤ)
    · cert_yes 188 [h.neg]
      exact Wp.done ⟨by decide, Or.inr ⟨fun ok => (not_lt_of_ge (small_iff.mp ok).1) hlo, rfl⟩⟩
    · cert_no 188 [h.neg]
      have hok : (P.den * x.G i j).natAbs ≤ coefficientCap x :=
        small_iff.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
      cert_assign 189 []
      refine Wp.jumpIf (fetch_at 190 (by decide)) (by cert_fits [h.rank]) ?_
      refine Wp.done ⟨by decide, Or.inl ⟨hok, ?_, ⟨?_, ?_⟩, ?_, ?_⟩⟩
      · have he : ((0 : ℤ) = (P.r : ℤ)) ↔ P.r = 0 := by omega
        cert_norm [Comparison.holds, h.rank, he]
        by_cases hr0 : P.r = 0
        · simp [hr0]
        · simp [hr0, Nat.pos_of_ne_zero hr0]
      · cert_norm [IndexAt, hi]
      · cert_norm [IndexAt, hj]
      · cert_norm [IndexAt]
      · cert_norm []

private theorem cell_exit {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (hp : c.pc = Code.Elimination.checkCertificateCell eliminationAt)
    (hij : PairAt i.val j.val c)
    (hl : c.mem scaledGramEntry = P.den * x.G i j)
    (hr : c.mem certificateSum = suffix (terms (x := x) P i j) 0)
    (hl' : (P.den * x.G i j).natAbs ≤ coefficientCap x)
    (hr' : (suffix (terms (x := x) P i j) 0).natAbs ≤ coefficientCap x) :
    Run x c fun k c' => k = 1 ∧
      Exit (eliminationAt + 214)
        (P.den * x.G i j = suffix (terms (x := x) P i j) 0) (PairAt i.val j.val) c' := by
  have hwl := small_wide hl'
  have hwr := small_wide hr'
  rw [← pc_eq hp]
  by_cases he : P.den * x.G i j = suffix (terms (x := x) P i j) 0
  · cert_no 213 [hl, hr]
    exact Wp.done ⟨rfl, Or.inl ⟨he, rfl, hij⟩⟩
  · cert_yes 213 [hl, hr]
    exact Wp.done ⟨rfl, Or.inr ⟨he, rfl⟩⟩

private theorem equation_test {x : Instance} {P : Plan x.t} {c : Config}
    (i j : Fin x.t) (hp : c.pc = Code.Elimination.certificateCell eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) (hij : PairAt i.val j.val c) :
    Run x c fun k c' => k ≤ 12 + 20 * P.r ∧
      Exit (eliminationAt + 214) (Equation x P i j) (PairAt i.val j.val) c' := by
  refine Wp.bind (run_agrees (start_cell i j hp h hw hij)) ?_
  intro k c' ⟨⟨hk, he⟩, kept⟩
  rcases he with ⟨hl, hp', hij', ha, hsc⟩ | ⟨hf, hp'⟩
  · have fixed := h.move hw.short kept
    refine Wp.bind (run_agrees (term_loop i j hw P.r 0 (by omega) hp' fixed hij' ha
      (fun q hq => (Nat.not_lt_zero _ hq).elim))) ?_
    intro k' c'' ⟨⟨hk', he'⟩, kept'⟩
    rcases he' with ⟨ht, hp'', hij'', ha', hsc', hm⟩ | ⟨hf, hp''⟩
    · have fixed' := fixed.move hw.short kept'
      refine Wp.bind (run_agrees (start_sum i j hp'' hw hij'' ha' hm)) ?_
      intro k₀ c₀ ⟨⟨hk₀, hp₀, hij₀, ha₀, hsc₀, hm₀, hac₀⟩, kept₀⟩
      have hs₀ : (c₀.mem certificateSum).natAbs ≤ coefficientCap x := by
        rw [hac₀, suffix_last]
        simp
      refine Wp.bind (sum_loop i j hw (fun q => ht q (Nat.zero_le _)) P.r le_rfl
        hp₀ (fixed'.move hw.short kept₀) hij₀ ha₀ hm₀ hac₀ hs₀) ?_
      intro k₁ c₁ ⟨hk₁, he₁⟩
      rcases he₁ with ⟨hs, hp₁, hij₁, hsc₁, hsu₁⟩ | ⟨hf, hp₁⟩
      · have hs' : SumsFit x.bc (terms (x := x) P i j) := by
          intro q hq
          exact hs q (by simpa only [terms_length] using hq)
        have hb : (suffix (terms (x := x) P i j) 0).natAbs ≤ coefficientCap x := by
          by_cases hr : P.r = 0
          · rw [← hr, suffix_last]
            simp
          · exact hs 0 (Nat.pos_of_ne_zero hr)
        refine Wp.mono (cell_exit i j hp₁ hij₁ (hsc₁.trans (hsc₀.trans (hsc'.trans hsc)))
          hsu₁ hl hb) ?_
        intro k₂ c₂ ⟨hk₂, he₂⟩
        refine ⟨by omega, ?_⟩
        rcases he₂ with ⟨heq, hp₂, hij₂⟩ | ⟨hf, hp₂⟩
        · exact Or.inl ⟨⟨hl, fun q => ht q (Nat.zero_le _), hs', heq⟩, hp₂, hij₂⟩
        · exact Or.inr ⟨fun ok => hf ok.2.2.2, hp₂⟩
      · exact Wp.done ⟨by omega, Or.inr ⟨fun ok => hf (fun q hq =>
          ok.2.2.1 q (by simpa only [terms_length] using hq)), hp₁⟩⟩
    · exact Wp.done ⟨by omega, Or.inr ⟨fun ok => hf (fun q _ => ok.2.1 q), hp''⟩⟩
  · exact Wp.done ⟨by omega, Or.inr ⟨fun ok => hf ok.1, hp'⟩⟩

/-! ## The two square loops and their exits -/

private structure Square where
  start : ℕ
  row : ℕ
  cell : ℕ
  nextColumn : ℕ
  nextRow : ℕ
  done : ℕ
  bound : Operand
  resetRow : phaseProgram[start]? = some (.assign tableRow (lit 0))
  testEmpty : phaseProgram[start + 1]? = some (.jumpIf .eq (reg tableRow) bound done)
  resetColumn : phaseProgram[row]? = some (.assign tableColumn (lit 0))
  incColumn : phaseProgram[nextColumn]? = some (.compute .add tableColumn (reg tableColumn) (lit 1))
  testColumn : phaseProgram[nextColumn + 1]? = some (.jumpIf .lt (reg tableColumn) bound cell)
  incRow : phaseProgram[nextRow]? = some (.compute .add tableRow (reg tableRow) (lit 1))
  testRow : phaseProgram[nextRow + 1]? = some (.jumpIf .lt (reg tableRow) bound row)
  firstRow : start + 2 = row
  firstCell : row + 1 = cell
  endColumn : nextColumn + 2 = nextRow
  endRow : nextRow + 2 = done
  targets : (row : ℤ) ≤ 1024 ∧ (cell : ℤ) ≤ 1024 ∧ (done : ℤ) ≤ 1024

private def distinctSquare : Square where
  start := eliminationAt + 168
  row := Code.Elimination.distinctRow eliminationAt
  cell := Code.Elimination.distinctPair eliminationAt
  nextColumn := Code.Elimination.nextDistinctPair eliminationAt
  nextRow := eliminationAt + 177
  done := Code.Elimination.startGramCertificate eliminationAt
  bound := reg rank
  resetRow := fetch_at 168 (by decide)
  testEmpty := fetch_at 169 (by decide)
  resetColumn := fetch_at 170 (by decide)
  incColumn := fetch_at 175 (by decide)
  testColumn := fetch_at 176 (by decide)
  incRow := fetch_at 177 (by decide)
  testRow := fetch_at 178 (by decide)
  firstRow := rfl
  firstCell := rfl
  endColumn := rfl
  endRow := rfl
  targets := by decide

private def gramSquare : Square where
  start := Code.Elimination.startGramCertificate eliminationAt
  row := Code.Elimination.certificateRow eliminationAt
  cell := Code.Elimination.certificateCell eliminationAt
  nextColumn := eliminationAt + 214
  nextRow := eliminationAt + 216
  done := accept
  bound := inp 0
  resetRow := fetch_at 179 (by decide)
  testEmpty := fetch_at 180 (by decide)
  resetColumn := fetch_at 181 (by decide)
  incColumn := fetch_at 214 (by decide)
  testColumn := fetch_at 215 (by decide)
  incRow := fetch_at 216 (by decide)
  testRow := fetch_at 217 (by decide)
  firstRow := rfl
  firstCell := rfl
  endColumn := rfl
  endRow := rfl
  targets := by decide

private def ReadsBound (x : Instance) (P : Plan x.t) (o : Operand) (N : ℕ) : Prop :=
  ∀ c M, Fixed x P c → M rank = c.mem rank →
    o.val x.input M = (N : ℤ) ∧ InRange (magnitude x) (o.ints x.input M)

private theorem readsRank {x : Instance} {P : Plan x.t} (hw : PlanBounds x P) :
    ReadsBound x P distinctSquare.bound P.r := by
  intro c M hc hm
  have hr : (P.r : ℤ) ≤ magnitude x := by
    have ht := (dimension_fits x).1
    have := hw.short
    omega
  refine ⟨hm.trans hc.rank, ?_⟩
  change InRange _ [(rank : ℤ), M rank]
  rw [hm, hc.rank]
  exact inRange_cons.mpr ⟨constant_fits x rank (by decide),
    inRange_cons.mpr ⟨⟨by omega, hr⟩, inRange_nil⟩⟩

private theorem readsHeight (x : Instance) (P : Plan x.t) :
    ReadsBound x P gramSquare.bound x.t := by
  intro c M hc hm
  have ht : x.input 0 = (x.t : ℤ) := inputArray_height x.n x.D x.B x.G
  refine ⟨ht, ?_⟩
  change InRange _ [0, x.input 0]
  rw [ht]
  exact inRange_cons.mpr ⟨constant_fits x 0 (by decide),
    inRange_cons.mpr ⟨⟨by omega, (dimension_fits x).1⟩, inRange_nil⟩⟩

private theorem jump_word_fits {x : Instance} {mem : ℕ → ℤ} {o : Operand}
    (regNo target : ℕ) (hr : (regNo : ℤ) ≤ 1024) (ht : (target : ℤ) ≤ 1024)
    (hv : -(magnitude x : ℤ) ≤ mem regNo ∧ mem regNo ≤ magnitude x)
    (hb : InRange (magnitude x) (o.ints x.input mem)) :
    InRange (magnitude x)
      ((reg regNo).ints x.input mem ++ o.ints x.input mem ++ [(target : ℤ)]) := by
  intro z hz
  simp only [Operand.ints_memory, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | hz | rfl
  · exact constant_fits x regNo ⟨by omega, hr⟩
  · exact hv
  · exact hb _ hz
  · exact constant_fits x target ⟨by omega, ht⟩

private theorem square_start {x : Instance} {P : Plan x.t} {N : ℕ} (S : Square)
    (hb : ReadsBound x P S.bound N) {c : Config} (hc : Fixed x P c) (hp : c.pc = S.start) :
    Run x c fun k c' => k = 2 ∧ c'.pc = (if N = 0 then S.done else S.row) ∧
      IndexAt tableRow 0 c' := by
  rw [← pc_eq hp]
  refine Wp.assign S.resetRow (inRange_cons.mpr ⟨constant_fits x tableRow (by decide),
    inRange_cons.mpr ⟨constant_fits x 0 (by decide), inRange_nil⟩⟩)
    (write_register (by decide)) ?_
  have hmem : (Function.update c.mem tableRow 0) rank = c.mem rank :=
    Function.update_of_ne (by decide) _ _
  have ⟨hv, hf⟩ := hb c _ hc hmem
  refine Wp.jumpIf S.testEmpty (jump_word_fits tableRow S.done (by decide) S.targets.2.2
    (by simpa only [Config.write, Operand.val_const, Function.update_self] using
      constant_fits x 0 (by decide)) hf) ?_
  refine Wp.done ⟨rfl, ?_, by simp [IndexAt, Config.write]⟩
  have : (0 : ℤ) = (N : ℤ) ↔ N = 0 := by omega
  simp [Comparison.holds, Config.write, hv, this, S.firstRow]

private theorem square_reset {x : Instance} (S : Square) {c : Config} {i : ℕ}
    (hp : c.pc = S.row) (hi : IndexAt tableRow i c) :
    Run x c fun k c' => k = 1 ∧ c'.pc = S.cell ∧ PairAt i 0 c' := by
  rw [← pc_eq hp]
  refine Wp.assign S.resetColumn (inRange_cons.mpr ⟨constant_fits x tableColumn (by decide),
    inRange_cons.mpr ⟨constant_fits x 0 (by decide), inRange_nil⟩⟩)
    (write_register (by decide)) ?_
  refine Wp.done ⟨rfl, S.firstCell, ?_, ?_⟩
  · simpa only [IndexAt, Config.write, Operand.val_const, Function.update_of_ne
      (show tableRow ≠ tableColumn by decide)] using hi
  · simp [IndexAt, Config.write]

private theorem square_advance {x : Instance} {P : Plan x.t} {N : ℕ}
    {r p yes no : ℕ} {o : Operand}
    (hb : ReadsBound x P o N) {c : Config} {i : ℕ}
    (hc : Fixed x P c) (hp : c.pc = p) (hr : r ∈ registers) (hrank : rank ≠ r)
    (hr' : (r : ℤ) ≤ 1024) (hy : (yes : ℤ) ≤ 1024)
    (hinc : phaseProgram[p]? = some (.compute .add r (reg r) (lit 1)))
    (htest : phaseProgram[p + 1]? = some (.jumpIf .lt (reg r) o yes))
    (hend : p + 2 = no) (hi : IndexAt r i c) (hij : i < N)
    (hn : (N : ℤ) ≤ magnitude x) :
    Run x c fun k c' => k = 2 ∧ c'.pc = (if i + 1 < N then yes else no) ∧
      IndexAt r (i + 1) c' ∧ (∀ q ≠ r, c'.mem q = c.mem q) := by
  change c.mem r = (i : ℤ) at hi
  have hv : -(magnitude x : ℤ) ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ magnitude x := by omega
  have hiw : -(magnitude x : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) ≤ magnitude x := by omega
  have hreg := constant_fits x r ⟨by omega, hr'⟩
  rw [← pc_eq hp]
  refine Wp.compute hinc rfl ?_ (write_register hr) ?_
  · change InRange _ [(r : ℤ), (r : ℤ), c.mem r, 1, c.mem r + 1]
    rw [hi]
    exact inRange_cons.mpr ⟨hreg, inRange_cons.mpr ⟨hreg,
      inRange_cons.mpr ⟨hiw, inRange_cons.mpr ⟨constant_fits x 1 (by decide),
        inRange_cons.mpr ⟨hv, inRange_nil⟩⟩⟩⟩⟩
  cert_norm [hi]
  have he : (Function.update c.mem r ((i : ℤ) + 1)) rank = c.mem rank :=
    Function.update_of_ne hrank _ _
  have ⟨he', hf⟩ := hb c _ hc he
  refine Wp.jumpIf htest (jump_word_fits r yes hr' hy
    (by simpa only [Function.update_self] using hv) hf) ?_
  refine Wp.done ⟨rfl, ?_, ?_, ?_⟩
  · have hh : (i : ℤ) + 1 < (N : ℤ) ↔ i + 1 < N := by omega
    simp [Comparison.holds, hh, he', hend]
  · simp [IndexAt]
  · intro q hq
    exact Function.update_of_ne hq _ _

private def CellRun (x : Instance) (P : Plan x.t) (S : Square) {N : ℕ} (cost : ℕ)
    (ok : Fin N → Fin N → Prop) : Prop :=
  ∀ i j c, c.pc = S.cell → Fixed x P c → PairAt i.val j.val c →
    Run x c fun k c' => k ≤ cost ∧ Exit S.nextColumn (ok i j) (PairAt i.val j.val) c'

private theorem square_columns {x : Instance} {P : Plan x.t} {N cost : ℕ}
    (S : Square) (hb : ReadsBound x P S.bound N) (hw : PlanBounds x P)
    (hN : (N : ℤ) ≤ magnitude x) (ok : Fin N → Fin N → Prop)
    (step : CellRun x P S cost ok) (i : Fin N) (m : ℕ) :
    ∀ (j : ℕ) {c : Config}, j + m = N →
      c.pc = (if j < N then S.cell else S.nextRow) →
      Fixed x P c → PairAt i.val j c →
      Run x c fun k c' => k ≤ (cost + 2) * m ∧
        Exit S.nextRow (∀ q : Fin N, j ≤ q.val → ok i q) (IndexAt tableRow i.val) c' := by
  induction m with
  | zero =>
    intro j c hm hp hc hij
    have he : j = N := by omega
    subst j
    exact Wp.done ⟨by omega, Or.inl ⟨fun q hq => (not_le_of_gt q.isLt hq).elim,
      by simpa using hp, hij.1⟩⟩
  | succ m ih =>
    intro j c hm hp hc hij
    have hj : j < N := by omega
    let q : Fin N := ⟨j, hj⟩
    rw [ite_eq_left hj] at hp
    have hbudget : (cost + 2) * (m + 1) = (cost + 2) * m + (cost + 2) := Nat.mul_succ _ _
    refine Wp.bind (run_agrees (step i q c hp hc hij)) ?_
    intro k c' ⟨⟨hk, he⟩, kept⟩
    rcases he with ⟨ho, hp', hpair⟩ | ⟨hf, hp'⟩
    · have hc' := hc.move hw.short kept
      refine Wp.bind (run_agrees (square_advance hb hc' hp' (by decide) (by decide)
        (by decide) S.targets.2.1 S.incColumn S.testColumn S.endColumn hpair.2 hj hN)) ?_
      intro k' c'' ⟨⟨hk', hp'', hcol, hkeep⟩, kept'⟩
      have hrow : IndexAt tableRow i.val c'' :=
        (hkeep _ (by decide)).trans hpair.1
      refine Wp.mono (ih (j + 1) (by omega) hp'' (hc'.move hw.short kept') ⟨hrow, hcol⟩) ?_
      intro k'' c₁ ⟨hkc, he'⟩
      refine ⟨by omega, ?_⟩
      rcases he' with ⟨hg, hp₁, hi₁⟩ | ⟨hf, hp₁⟩
      · refine Or.inl ⟨?_, hp₁, hi₁⟩
        intro q' hq'
        by_cases heq : q'.val = j
        · have : q' = q := Fin.ext heq
          exact this ▸ ho
        · exact hg q' (by omega)
      · exact Or.inr ⟨fun ok' => hf (fun q hq => ok' q (by omega)), hp₁⟩
    · exact Wp.done ⟨by omega, Or.inr ⟨fun ok' => hf (ok' q le_rfl), hp'⟩⟩

private theorem square_rows {x : Instance} {P : Plan x.t} {N cost : ℕ}
    (S : Square) (hb : ReadsBound x P S.bound N) (hw : PlanBounds x P)
    (hN : (N : ℤ) ≤ magnitude x) (ok : Fin N → Fin N → Prop)
    (step : CellRun x P S cost ok) (m : ℕ) :
    ∀ (i : ℕ) {c : Config}, i + m = N →
      c.pc = (if i < N then S.row else S.done) →
      Fixed x P c → IndexAt tableRow i c →
      Run x c fun k c' => k ≤ (3 + (cost + 2) * N) * m ∧
        Exit S.done (∀ q : Fin N, i ≤ q.val → ∀ j : Fin N, ok q j) (fun _ => True) c' := by
  induction m with
  | zero =>
    intro i c hm hp hc hi
    have he : i = N := by omega
    subst i
    exact Wp.done ⟨by omega, Or.inl ⟨fun q hq => (not_le_of_gt q.isLt hq).elim,
      by simpa using hp, trivial⟩⟩
  | succ m ih =>
    intro i c hm hp hc hi
    have hi' : i < N := by omega
    have hN0 : 0 < N := by omega
    let q : Fin N := ⟨i, hi'⟩
    have hbudget : (3 + (cost + 2) * N) * (m + 1) =
        (3 + (cost + 2) * N) * m + (3 + (cost + 2) * N) :=
      Nat.mul_succ _ _
    rw [ite_eq_left hi'] at hp
    refine Wp.bind (run_agrees (square_reset S hp hi)) ?_
    intro k c' ⟨⟨hk, hp', hpair⟩, kept⟩
    have hc' := hc.move hw.short kept
    have hstart : c'.pc = (if 0 < N then S.cell else S.nextRow) := by
      rwa [ite_eq_left hN0]
    refine Wp.bind (run_agrees (square_columns S hb hw hN ok step q N 0
      (by omega) hstart hc' hpair)) ?_
    intro k' c'' ⟨⟨hk', he'⟩, kept'⟩
    rcases he' with ⟨ho, hp'', hrow⟩ | ⟨hf, hp''⟩
    · have hc'' := hc'.move hw.short kept'
      refine Wp.bind (run_agrees (square_advance hb hc'' hp'' (by decide) (by decide)
        (by decide) S.targets.1 S.incRow S.testRow S.endRow hrow hi' hN)) ?_
      intro k'' c₁ ⟨⟨hk'', hp₁, hrow₁, _⟩, kept₁⟩
      refine Wp.mono (ih (i + 1) (by omega) hp₁ (hc''.move hw.short kept₁) hrow₁) ?_
      intro k₁ c₂ ⟨hk₁, he₂⟩
      refine ⟨by rw [hbudget]; omega, ?_⟩
      rcases he₂ with ⟨ho₂, hp₂, _⟩ | ⟨hf₂, hp₂⟩
      · refine Or.inl ⟨?_, hp₂, trivial⟩
        intro q' hq' j
        by_cases heq : q'.val = i
        · have : q' = q := Fin.ext heq
          exact this ▸ ho j (Nat.zero_le _)
        · exact ho₂ q' (by omega) j
      · exact Or.inr ⟨fun ok' => hf₂ (fun q hq => ok' q (by omega)), hp₂⟩
    · exact Wp.done ⟨by rw [hbudget]; omega,
        Or.inr ⟨fun ok' => hf (fun j _ => ok' q le_rfl j), hp''⟩⟩

private theorem square_run {x : Instance} {P : Plan x.t} {N cost : ℕ}
    (S : Square) (hb : ReadsBound x P S.bound N) (hw : PlanBounds x P)
    (hN : (N : ℤ) ≤ magnitude x) (ok : Fin N → Fin N → Prop)
    (step : CellRun x P S cost ok) {c : Config} (hp : c.pc = S.start) (hc : Fixed x P c) :
    Run x c fun k c' => k ≤ 2 + (3 + (cost + 2) * N) * N ∧
      Exit S.done (∀ i j, ok i j) (fun _ => True) c' := by
  refine Wp.bind (run_agrees (square_start S hb hc hp)) ?_
  intro k c' ⟨⟨hk, hp', hr⟩, kept⟩
  have hp'' : c'.pc = (if 0 < N then S.row else S.done) := by
    by_cases h : N = 0
    · simpa [h] using hp'
    · simpa [h, Nat.pos_of_ne_zero h] using hp'
  refine Wp.mono (square_rows S hb hw hN ok step N 0 (by omega) hp''
    (hc.move hw.short kept) hr) ?_
  intro k' c'' ⟨hk', he⟩
  refine ⟨by omega, ?_⟩
  rcases he with ⟨ho, hp'', _⟩ | ⟨hf, hp''⟩
  · exact Or.inl ⟨fun i => ho i (Nat.zero_le _), hp'', trivial⟩
  · exact Or.inr ⟨fun h => hf (fun i _ => h i), hp''⟩

private theorem run_certificate {x : Instance} {P : Plan x.t} {c : Config}
    (hp : c.pc = Code.Elimination.checkDenominator eliminationAt)
    (h : Fixed x P c) (hw : PlanBounds x P) :
    Run x c fun k c' => k ≤ 128 * (x.t + 1) ^ 3 ∧
      ((Good x P ∧ c'.pc = pivotCopyAt) ∨ (¬Good x P ∧ c'.pc = fullSetupAt)) := by
  have hdim := (dimension_fits x).1
  have hr : (P.r : ℤ) ≤ magnitude x := by have := hw.short; omega
  have ht' : 0 ≤ x.t := Nat.zero_le _
  have hr' := hw.short
  have hb₁ : (3 + 6 * P.r) * P.r ≤ (3 + 6 * x.t) * x.t := by gcongr
  have hb₂ : (3 + ((12 + 20 * P.r) + 2) * x.t) * x.t ≤
      (3 + ((12 + 20 * x.t) + 2) * x.t) * x.t := by gcongr
  have budget : 2 + (2 + (3 + 6 * P.r) * P.r) +
      (2 + (3 + ((12 + 20 * P.r) + 2) * x.t) * x.t) + 1 ≤ 128 * (x.t + 1) ^ 3 := by
    have htt : 0 ≤ x.t * x.t := Nat.zero_le _
    have httt : 0 ≤ x.t * x.t * x.t := Nat.zero_le _
    nlinarith only [hb₁, hb₂, ht', htt, httt]
  refine Wp.bind (run_agrees (tests hp h hw)) ?_
  intro k c' ⟨⟨hk, he⟩, kept⟩
  rcases he with ⟨hd, hp', _⟩ | ⟨hf, hp'⟩
  · have hc' := h.move hw.short kept
    have ds : CellRun x P distinctSquare 4 (PairOK P) := by
      intro i j c hi hcc hij
      exact distinct_test i j hi hcc hw hij
    refine Wp.bind (run_agrees (square_run distinctSquare (readsRank hw) hw hr
      (PairOK P) ds hp' hc')) ?_
    intro k' c'' ⟨⟨hk', he'⟩, kept'⟩
    norm_num only [Nat.reduceAdd] at hk'
    rcases he' with ⟨hi, hp'', _⟩ | ⟨hf, hp''⟩
    · have gs : CellRun x P gramSquare (12 + 20 * P.r) (Equation x P) := by
        intro i j c hi hcc hij
        exact equation_test i j hi hcc hw hij
      refine Wp.bind (square_run gramSquare (readsHeight x P) hw hdim
        (Equation x P) gs hp'' (hc'.move hw.short kept')) ?_
      intro k'' c₀ ⟨hk'', he₀⟩
      rcases he₀ with ⟨heq, hp₀, _⟩ | ⟨hf, hp₀⟩
      · refine Wp.mono (success_exit x hp₀) ?_
        intro k₀ c₁ ⟨hk₀, hp₁⟩
        exact ⟨by omega, Or.inl ⟨⟨hd, hi, heq⟩, hp₁⟩⟩
      · refine Wp.mono (failure_exit x hp₀) ?_
        intro k₀ c₁ ⟨hk₀, hp₁⟩
        exact ⟨by omega, Or.inr ⟨fun ok => hf ok.2.2, hp₁⟩⟩
    · refine Wp.mono (failure_exit x hp'') ?_
      intro k₀ c₁ ⟨hk₀, hp₁⟩
      exact ⟨by omega, Or.inr ⟨fun ok => hf ok.2.1, hp₁⟩⟩
  · refine Wp.mono (failure_exit x hp') ?_
    intro k₀ c₁ ⟨hk₀, hp₁⟩
    exact ⟨by omega, Or.inr ⟨fun ok => hf ok.1, hp₁⟩⟩

private def quiet : Instruction → Bool
  | .append _ | .endRecord => false
  | _ => true

private theorem quiet_exec {I : ℕ → ℤ} {c c' : Config} {i : Instruction}
    (hq : quiet i = true) (hx : i.exec I c = some c') :
    c'.current = c.current ∧ c'.records = c.records := by
  cases i with
  | assign | jumpIf | jump =>
    simp only [Instruction.exec, Option.some.injEq] at hx
    subst c'
    exact ⟨rfl, rfl⟩
  | compute =>
    simp only [Instruction.exec, Option.map_eq_some_iff] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact ⟨rfl, rfl⟩
  | load | loadInput | store =>
    simp only [Instruction.exec] at hx
    split at hx
    · simp only [Option.some.injEq] at hx
      subst c'
      exact ⟨rfl, rfl⟩
    · simp at hx
  | append | endRecord => simp [quiet] at hq
  | halt => simp [Instruction.exec] at hx

private theorem all_quiet_startLoop (i b d) :
    (Code.Elimination.startLoop i b d).all quiet = true := rfl
private theorem all_quiet_nextLoop (i b r) :
    (Code.Elimination.nextLoop i b r).all quiet = true := rfl
private theorem all_quiet_gridIndices (r c cols) :
    (Code.Elimination.gridIndices r c cols).all quiet = true := rfl
private theorem all_quiet_gridRead (d r cols c) :
    (Code.Elimination.gridRead d r cols c).all quiet = true := rfl
private theorem all_quiet_checked (w f) :
    (Code.Elimination.checked w f).all quiet = true := rfl
private theorem all_quiet_exactQuotient (f) :
    (Code.Elimination.exactQuotient f).all quiet = true := rfl
private theorem all_quiet_fill (a v c b) :
    (Code.Elimination.fill a v c b).all quiet = true := rfl
private theorem all_quiet_dotSum (a d f) :
    (Code.Elimination.dotSum a d f).all quiet = true := rfl

private theorem all_quiet_checkAll (b c r t) :
    (Code.Elimination.checkAll b c r t).all quiet = t.all quiet := by
  simp [Code.Elimination.checkAll, Code.Elimination.nextLoop, quiet]

private theorem all_quiet_grid (a v cols cnt cAt cell) :
    (Code.Elimination.grid a v cols cnt cAt cell).all quiet = cell.all quiet := by
  simp [Code.Elimination.grid, Code.Elimination.gridIndices, Code.Elimination.fill,
    Code.Elimination.nextLoop, quiet]

private theorem phaseProgram_eq : phaseProgram = firstSetupBlock ++ eliminationBlock := by
  have hlen : (firstSetupBlock ++ eliminationBlock).length = fullSetupAt := by
    rw [List.length_append, fullSetupAt_eq, eliminationBlock_length]
    rfl
  unfold phaseProgram listingProgram
  simp only [List.append_assoc]
  rw [← List.append_assoc firstSetupBlock eliminationBlock, ← hlen, List.take_left]

private theorem phaseProgram_quiet : phaseProgram.all quiet = true := by
  rw [phaseProgram_eq, List.all_append, Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  unfold eliminationBlock Code.Elimination.code
  simp only [List.all_append, all_quiet_startLoop, all_quiet_nextLoop, all_quiet_checkAll,
    all_quiet_gridIndices, all_quiet_gridRead, all_quiet_checked, all_quiet_exactQuotient,
    all_quiet_fill, all_quiet_grid, all_quiet_dotSum, Bool.and_true]
  rfl

private theorem to_listing {x : Instance} {c c' : Config} {k : ℕ}
    (h : Runs phaseProgram x.input (magnitude x) (cells x) c k c') :
    Runs listingProgram x.input (magnitude x) (cells x) c k c' ∧
      c'.current = c.current ∧ c'.records = c.records := by
  have hquiet : phaseProgram.all quiet = true := phaseProgram_quiet
  induction h with
  | refl => exact ⟨.refl _, rfl, rfl⟩
  | @cons c c₁ c₂ k i hf hw hA hs htail ih =>
    have hi : i ∈ phaseProgram := List.mem_of_getElem? hf
    have hq := List.all_eq_true.mp hquiet i hi
    have hx := exec_of_step hf hs
    have ⟨hc, hr⟩ := quiet_exec hq hx
    have hf' : listingProgram[c.pc]? = some i := by
      unfold phaseProgram at hf
      have hlt := (List.getElem?_eq_some_iff.mp hf).1
      rw [List.length_take] at hlt
      rwa [List.getElem?_take_of_lt (hlt.trans_le (Nat.min_le_left _ _))] at hf
    exact ⟨.cons hf' hw hA (by simp [step, hf', hx]) ih.1,
      ih.2.1.trans hc, ih.2.2.trans hr⟩

end Certificate

open Certificate in
/-- The certificate phase checks that the denominator is positive and the rank is at most the
width. It then checks that the pivot row indices are distinct. For each Gram entry, it checks
the scaled entry, each term and each suffix sum. Their absolute values must be at most the
coefficient cap. The scaled entry must equal the sum of the terms.

The first failed test branches to `eliminationRejectAt`. The instruction there jumps to
`fullSetupAt`. If all tests pass, the machine jumps to `pivotCopyAt` with the plan intact. -/
theorem certificate_contract (x : Instance) : CertificateContract x (optionElimination x) := by
  intro c z hp hstate hspace _ hplan
  have hb : PlanBounds x z.plan := ⟨z.short, z.width.1, z.width.2⟩
  obtain ⟨k, c', hx, hk, hpc⟩ := run_certificate hp ⟨hstate, hplan⟩ hb
  obtain ⟨h, hcurrent, hrecords⟩ := to_listing hx
  have hf : Agrees (cells x) (magnitude x) c c' := h.iterate ▸ h.agrees k le_rfl
  have hs : Within listingProgram x.input x.size c k (eliminationCost x)
      (eliminationSpaceLimit x) c' :=
    ⟨h.iterate, h.defined, h.cost_sum.trans (time_bound x k hk),
      fun j hj => eliminationSpace_le (within_elimination_space (h.agrees j hj) hspace)⟩
  refine ⟨k, c', hs, keep_state hf hstate, within_elimination_space hf hspace,
    hcurrent, hrecords, ?_⟩
  rw [certificate_value]
  rcases hpc with ⟨hg, hp'⟩ | ⟨hg, hp'⟩
  · rw [ite_eq_left hg]
    exact ⟨hp', keep_plan hf hstate hb.short hplan⟩
  · rw [ite_eq_right hg]
    exact hp'

end HadamardCount.Listing.Machine
