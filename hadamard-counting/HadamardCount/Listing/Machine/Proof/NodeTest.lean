/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Tactic
import HadamardCount.Listing.Machine.Input

/-! # The test of the newest row of a prefix -/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions

private theorem decode_cons_old {E m n w : ℕ} {p : List ℕ} (i : Fin m) (j : Fin n)
    (hi : i.val < p.length) :
    decode E m n (w :: p) i j = decode E m n p i j := by
  rw [decode_row, decode_row, List.reverse_cons, List.getElem?_append_left (by simpa using hi)]

private theorem decode_cons_new {E m n w : ℕ} {p : List ℕ} (i : Fin m) (j : Fin n)
    (hi : i.val = p.length) :
    decode E m n (w :: p) i j = decodeRow E n w j := by
  rw [decode_row, hi, List.reverse_cons]
  simp [List.length_reverse]

private def NewestLetters {x : Instance} (r : Route x) (w : ℕ) : Prop :=
  x.D = .sign → ∀ j : Fin x.n, decodeRow r.E x.n w j ≠ 0

private def NewestPairs {x : Instance} (r : Route x) (p : List ℕ)
    (i : Fin r.rows) (A : ZMat r.rows x.n) : Prop :=
  ∀ j : Fin r.rows, j.val < p.length →
    rowGram A i j = r.gram i j ∧ rowGram A i j = r.gram j i

private theorem newest_letter_iff {x : Instance} (r : Route x) (w : ℕ) :
    NewestLetters r w ↔ ∀ j : Fin x.n, x.D.Allows (decodeRow r.E x.n w j) := by
  have hm (h : x.D = .sign ∨ x.D = .ternary) : r.E ≤ 1 :=
    clippedBound_le_one h _ _
  unfold NewestLetters
  constructor
  · intro h j
    have hb := decodeRow_bounds r.E x.n w j
    cases hd : x.D with
    | sign =>
      have he := hm (Or.inl hd)
      have hz := h hd j
      simp only [Alphabet.Allows]
      omega
    | ternary =>
      have he := hm (Or.inr hd)
      simp only [Alphabet.Allows]
      omega
    | integers => trivial
  · intro h hd j
    have hj := h j
    rw [hd] at hj
    change decodeRow r.E x.n w j = 1 ∨ decodeRow r.E x.n w j = -1 at hj
    omega

private theorem rowGram_comm_entry {m n : ℕ} (A : ZMat m n) (i j : Fin m) :
    rowGram A i j = rowGram A j i := by
  simp only [rowGram, Matrix.mul_apply, Matrix.transpose_apply, mul_comm (A i _) (A j _)]

private theorem newest_row_test {x : Instance} (r : Route x) (p : List ℕ) (w : ℕ)
    (hn : NewRow r p w) (hi : p.length < r.rows) :
    prefixTestPasses r.E x.n x.D r.gram (w :: p) = true ↔
      NewestLetters r w ∧
        NewestPairs r p ⟨p.length, hi⟩ (decode r.E r.rows x.n (w :: p)) := by
  rcases hn with ⟨hp, _, hnorm⟩
  rw [prefixTestPasses_eq] at hp ⊢
  simp only [good, decide_eq_true_eq] at hp ⊢
  let i : Fin r.rows := ⟨p.length, hi⟩
  let A := decode r.E r.rows x.n (w :: p)
  change valid r.E x.n x.D r.gram (w :: p) ↔ NewestLetters r w ∧ NewestPairs r p i A
  have hi' : i.val < (w :: p).length := by simp [i]
  have he (j : Fin x.n) : A i j = decodeRow r.E x.n w j := decode_cons_new _ _ rfl
  have hold (k : Fin r.rows) (hk : k.val < p.length) : A k = decode r.E r.rows x.n p k :=
    funext fun j => decode_cons_old k j hk
  rw [newest_letter_iff]
  constructor
  · intro h
    refine ⟨fun j => he j ▸ h.2.2.1 i hi' j, fun j hj => ⟨?_, ?_⟩⟩
    · exact h.2.2.2 i j hi' (by simp; omega)
    · rw [rowGram_comm_entry A i j]
      exact h.2.2.2 j i (by simp; omega) hi'
  · rintro ⟨hLetters, hPairs⟩
    refine ⟨by simpa using hi, hp.2.1, ?_, ?_⟩
    · intro k hk j
      by_cases h : k.val < p.length
      · change x.D.Allows (A k j)
        rw [hold k h]
        exact hp.2.2.1 k h j
      · have hk' : k = i := Fin.ext (by simp only [List.length_cons] at hk; dsimp [i]; omega)
        subst k
        change x.D.Allows (A i j)
        exact he j ▸ hLetters j
    · intro a b ha hb
      by_cases haj : a.val < p.length
      · by_cases hbj : b.val < p.length
        · change (∑ j, A a j * A b j) = _
          rw [hold a haj, hold b hbj]
          exact hp.2.2.2 a b haj hbj
        · have hbi : b = i := Fin.ext (by simp only [List.length_cons] at hb; dsimp [i]; omega)
          subst b
          change rowGram A a i = _
          rw [rowGram_comm_entry A a i]
          exact (hPairs a haj).2
      · have hai : a = i := Fin.ext (by simp only [List.length_cons] at ha; dsimp [i]; omega)
        subst a
        by_cases hbj : b.val < p.length
        · exact (hPairs b hbj).1
        · have hbi : b = i := Fin.ext (by simp only [List.length_cons] at hb; dsimp [i]; omega)
          subst b
          change rowGram A i i = _
          rw [Counting.rowGram_diag]
          simp only [he]
          simpa [Listing.Search.rowNormSq, Listing.Search.nextTarget, hi, i] using hnorm

/-- Register addresses writable during the node validity test. -/
abbrev nodeCells : Finset ℕ := Finset.Ico 37 48

/-- Weakest-precondition execution predicate for the node validity test on route `r`. -/
abbrev NodeRun {x : Instance} (r : Route x) (c : Config) :=
  Wp listingProgram x.input (2 ^ r.W - 1) nodeCells c

private def gramBase {x : Instance} : Route x → ℕ
  | .full => 4
  | .pivot _ => pivotGramBase

private def gramLoad {x : Instance} : Route x → ℕ → Address → Instruction
  | .full => .loadInput
  | .pivot _ => .load

private theorem node_fetch {x : Instance} (r : Route x) {j : ℕ} {i : Instruction}
    (hj : j < 78)
    (h : (Code.Search.searchBody r.bodyAt (gramBase r) (gramLoad r))[j]? = some i) :
    listingProgram[r.bodyAt + j]? = some i := by
  cases r with
  | full =>
    have he := fullSearch_placed (Code.Search.fullStart.length + j) (by
      change 2 + j < 95
      omega)
    rw [← Nat.add_assoc] at he
    refine he.trans ?_
    change (Code.Search.fullStart ++
      Code.Search.searchBody _ _ _ ++ _)[Code.Search.fullStart.length + j]? = _
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change j < 78; exact hj)]
    exact h
  | pivot P =>
    have he := pivotSearch_placed (Code.Search.pivotStart.length + j) (by
      change 5 + j < 99
      omega)
    rw [← Nat.add_assoc] at he
    refine he.trans ?_
    change (Code.Search.pivotStart ++
      Code.Search.searchBody _ _ _ ++ _)[Code.Search.pivotStart.length + j]? = _
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by change j < 78; exact hj)]
    exact h

private def position {x : Instance} (r : Route x) (i k : ℕ) : ℕ :=
  r.stack + 2 * (i * x.n + k)

private def nodeDigit {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i : Fin r.rows) (k : ℕ) : ℤ :=
  if h : k < x.n then A i (Fin.rev ⟨k, h⟩) else 0

private theorem stack_digit {x : Instance} (r : Route x) {p : List ℕ} {c : Config}
    (hf : SearchState r p c) (i : Fin r.rows) (hi : i.val < p.length) (k : ℕ) (hk : k < x.n) :
    c.mem (position r i.val k + 1) = nodeDigit r (decode r.E r.rows x.n p) i k := by
  unfold nodeDigit
  rw [dite_eq_left hk]
  have he : x.n - 1 - (Fin.rev (⟨k, hk⟩ : Fin x.n)).val = k := by
    rw [Fin.val_rev]
    change x.n - 1 - (x.n - (k + 1)) = k
    omega
  simpa only [position, he] using hf.2.2.2.2.2.2.2.2.2.2.2 i (Fin.rev ⟨k, hk⟩) hi

private def dotPrefix {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i j : Fin r.rows) (k : ℕ) : ℤ :=
  ∑ a ∈ Finset.range k, nodeDigit r A i a * nodeDigit r A j a

private theorem dotPrefix_add {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i j : Fin r.rows) (k : ℕ) :
    dotPrefix r A i j (k + 1) =
      dotPrefix r A i j k + nodeDigit r A i k * nodeDigit r A j k := Finset.sum_range_succ _ _

private theorem dotPrefix_eq {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i j : Fin r.rows) : dotPrefix r A i j x.n = rowGram A i j := by
  unfold dotPrefix rowGram
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [nodeDigit, Fin.isLt, dite_eq_left, Matrix.mul_apply, Matrix.transpose_apply]
  exact Equiv.sum_comp (Fin.revPerm : Equiv (Fin x.n) (Fin x.n)) (fun k => A i k * A j k)

private theorem digit_abs {x : Instance} (r : Route x) (p : List ℕ) (i : Fin r.rows) (k : ℕ) :
    (nodeDigit r (decode r.E r.rows x.n p) i k).natAbs ≤ r.E := by
  by_cases hk : k < x.n
  · rw [nodeDigit, dite_eq_left hk, decode_row]
    have h := decodeRow_bounds r.E x.n ((p.reverse[i.val]?).getD 0) (Fin.rev ⟨k, hk⟩)
    omega
  · simp [nodeDigit, hk]

private theorem digit_product {x : Instance} (r : Route x) (p : List ℕ)
    (i j : Fin r.rows) (k : ℕ) :
    (nodeDigit r (decode r.E r.rows x.n p) i k *
      nodeDigit r (decode r.E r.rows x.n p) j k).natAbs ≤ r.E ^ 2 := by
  rw [Int.natAbs_mul, pow_two]
  exact Nat.mul_le_mul (digit_abs r p i k) (digit_abs r p j k)

private theorem dotPrefix_abs {x : Instance} (r : Route x) (p : List ℕ)
    (i j : Fin r.rows) (k : ℕ) :
    (dotPrefix r (decode r.E r.rows x.n p) i j k).natAbs ≤ k * r.E ^ 2 := by
  induction k with
  | zero => simp [dotPrefix]
  | succ k ih =>
    rw [dotPrefix_add, Nat.succ_mul]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih (digit_product r p i j k))

private theorem node_value_caps {x : Instance} (r : Route x) :
    r.E ≤ 2 ^ r.W - 1 ∧ r.E ^ 2 ≤ 2 ^ r.W - 1 ∧ x.n * r.E ^ 2 ≤ 2 ^ r.W - 1 ∧
      maxEntry r.gram ≤ 2 ^ r.W - 1 := by
  have hh := limit_le_pow_width (n := x.n) r.gram (radius_le_maxEntry x.D (some x.E) r.gram)
  have he : r.W - 1 ≤ r.W := Nat.sub_le _ _
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) he
  change limit r.E x.n r.gram < 2 ^ (r.W - 1) at hh
  unfold limit at hh
  omega

private theorem node_address_caps {x : Instance} (r : Route x) :
    1024 + r.stack + 2 * (r.rows * x.n) + 4 * (r.rows * r.rows) + 4 * r.rows + 4 * x.n ≤
      2 ^ r.W - 1 := by
  let m := r.rows
  let n := x.n
  let b := gramBits r.gram
  let H := coreWidth m n b
  have hp {k : ℕ} (h : k ≤ H) : 2 ^ k ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) h
  have hn' : n ≤ (b + 2) * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ b + 2 by omega)
  have h1024 : 1024 ≤ 2 ^ H := hp (k := 10) (by dsimp [H, coreWidth]; omega)
  have hm : m ≤ 2 ^ H := Nat.lt_two_pow_self.le.trans (hp (k := m) (by dsimp [H, coreWidth]; omega))
  have hn : n ≤ 2 ^ H := Nat.lt_two_pow_self.le.trans (hp (k := n) (by dsimp [H, coreWidth]; omega))
  have hmm : m * m ≤ 2 ^ H := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact hp (by dsimp [H, coreWidth]; omega)
  have hnn : n * n ≤ 2 ^ H := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact hp (by dsimp [H, coreWidth]; omega)
  have hmn : m * n ≤ 2 ^ H := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact hp (by dsimp [H, coreWidth]; omega)
  have hs : r.stack ≤ 134 + 4 * (n * n) + 5 * (m * m) + 2 * m + m * n := by
    cases r with
    | full =>
      simp [Route.stack, fullStackStart, candidateStart, eliminationStart, m, n,
        Route.rows, Nat.mul_assoc]
      omega
    | pivot P =>
      simp only [Route.stack, pivotStackStart, Nat.mul_assoc, n]
      omega
  change 1024 + r.stack + 2 * (m * n) + 4 * (m * m) + 4 * m + 4 * n ≤ 2 ^ (H + 6) - 1
  rw [pow_add]
  change _ ≤ 2 ^ H * 64 - 1
  omega

private theorem position_bound {x : Instance} (r : Route x) {i k : ℕ}
    (hi : i < r.rows) (hk : k ≤ x.n) :
    position r i k ≤ r.stack + 2 * (r.rows * x.n) := by
  have hm := Nat.mul_le_mul_right x.n (show i + 1 ≤ r.rows by omega)
  rw [Nat.add_mul] at hm
  unfold position
  omega

private theorem position_succ {x : Instance} (r : Route x) (i k : ℕ) :
    (position r i k : ℤ) + 2 = position r i (k + 1) := by unfold position; push_cast; ring

private theorem position_end {x : Instance} (r : Route x) (i : ℕ) :
    position r i x.n = position r (i + 1) 0 := by unfold position; ring

private theorem node_count_bound (m n l : ℕ) (D : Alphabet) (hl : l < m) :
    12 + 4 * n + l * (13 + 7 * n) ≤ 15 + (l + 1) + (prefixTest m n D).ops (l + 1) := by
  have hCoord (i : Fin m) (j : Fin n) :
      5 ≤ (coord i j).ops (l + 1) := by simp [coord, Expr.ops]
  have hDot (i j : Fin m) :
      2 + n * 7 ≤ (dot n i j).ops (l + 1) := by
    simp only [dot, Expr.ops]
    apply Nat.add_le_add_left
    calc
      n * 7 = ∑ _k : Fin n, 7 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have h₁ := hCoord i k
        have h₂ := hCoord j k
        omega
  have hPairs :
      m * (m * (17 + 7 * n)) ≤
        (Expr.all m (fun i => .all m (fun j => .bin .disj (inactive i)
          (.bin .disj (inactive j) (.bin .eq (dot n i j) (.atG i j)))))).ops (l + 1) := by
    simp only [Expr.ops, inactive]
    have h (i : Fin m) : m * (17 + 7 * n) ≤
        (∑ j : Fin m, (3 + (3 + ((dot n i j).ops (l + 1) + 3 + 1) + 1) + 1 + 3)) := by
      calc
        _ = ∑ _j : Fin m, (17 + 7 * n) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => by have := hDot i j; omega
    have hh : m * (m * (17 + 7 * n)) ≤
        ∑ i : Fin m, ((2 + ∑ j : Fin m,
          (3 + (3 + ((dot n i j).ops (l + 1) + 3 + 1) + 1) + 1 + 3)) + 3) := by
      calc
        _ = ∑ _i : Fin m, m * (17 + 7 * n) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by have := h i; omega
    exact hh.trans (by simp)
  have hmat : l * (13 + 7 * n) + 4 * n ≤ m * (m * (17 + 7 * n)) := by
    have h₁ : l * (13 + 7 * n) ≤ l * (m * (17 + 7 * n)) := by
      apply Nat.mul_le_mul_left
      have hm : 1 ≤ m := by omega
      have h := Nat.mul_le_mul_right (17 + 7 * n) hm
      omega
    have h₂ : 4 * n ≤ m * (17 + 7 * n) := by
      have h := Nat.mul_le_mul_right (17 + 7 * n) (show 1 ≤ m by omega)
      omega
    calc
      _ ≤ (l + 1) * (m * (17 + 7 * n)) := by rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold prefixTest
  simp only [Expr.ops] at hPairs ⊢
  omega

theorem node_keep {V : ℕ} {c c' : Config} (h : Agrees nodeCells V c c')
    {a : ℕ} (ha : a < 37 ∨ 48 ≤ a) : c'.mem a = c.mem a := by
  exact ((h a).resolve_right (fun h' => by
    have := Finset.mem_Ico.mp h'.1
    omega)).1

private def NodePlan {x : Instance} (r : Route x) (c : Config) : Prop :=
  match r with
  | .full => True
  | .pivot P => (x.elimination.plan = some P) ∧ planCells.Holds P c.mem ∧ HoldsPivotGram P c

theorem node_keeps {x : Instance} {r : Route x} {p : List ℕ} {c c' : Config}
    (keep : ∀ a, a < 37 ∨ 48 ≤ a → c'.mem a = c.mem a)
    (hc : c'.current = c.current) (hf : SearchState r p c) :
    SearchState r p c' := by
  have above (a : ℕ) (ha : 128 ≤ a) := keep a (Or.inr (by omega))
  obtain ⟨⟨⟨hn, he, hP⟩, hr, hstride, hd, hb, hnb⟩, hecur, hlen, hw,
    hrc, hs, hdepth, hrb, hre, hlev, hmat, hstk⟩ := hf
  have he' : EliminationState x c' := by
    unfold EliminationState FirstSetupState at he ⊢
    simpa only [keep Reg.maximumEntry (by decide), keep Reg.maxDiagonal (by decide),
      keep Reg.nonnegative (by decide), keep Reg.entryLimit (by decide),
      keep Reg.gramBitCount (by decide), keep Reg.coefficientBits (by decide),
      keep Reg.positiveCap (by decide), keep Reg.negativeCap (by decide),
      keep Reg.gramCells (by decide), keep Reg.pivotRowsBase (by decide),
      keep Reg.firstTableBase (by decide), keep Reg.secondTableBase (by decide),
      keep Reg.termsBase (by decide), keep Reg.coefficientsBase (by decide),
      keep Reg.candidateBase (by decide), keep Reg.fullStackBase (by decide)] using he
  have hP' : NodePlan r c' := by
    revert hP
    cases r with
    | full => intro _; trivial
    | pivot P =>
      rintro ⟨hplan, hp, hg⟩
      refine ⟨hplan, ?_, ?_⟩
      · simp only [PlanCells.Holds, planCells, keep Reg.rank (by decide),
          keep Reg.denominator (by decide),
          keep Reg.pivotRowsBase (by decide), keep Reg.coefficientsBase (by decide)] at hp ⊢
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_, ?_⟩
        · intro a
          rw [above _ (by
            rw [he.2.2.2.2.2.2.1, Int.toNat_natCast]
            unfold eliminationStart
            omega)]
          exact hp.2.2.2.2.1 a
        · intro i a
          have hcb : c.mem Reg.coefficientsBase =
              ((eliminationStart x.n + 2 * x.t + 4 * x.t * x.t : ℕ) : ℤ) := by
            push_cast
            exact he.2.2.2.2.2.2.2.2.2.2.1
          rw [above _ (by rw [hcb, Int.toNat_natCast]; unfold eliminationStart; omega)]
          exact hp.2.2.2.2.2 i a
      · intro i j
        rw [above _ (by change 128 ≤ 128 + _ + _; omega)]
        exact hg i j
  refine ⟨⟨⟨hn, he', hP'⟩,
      (keep _ (by decide)).trans hr, (keep _ (by decide)).trans hstride,
      (keep _ (by decide)).trans hd,
      (keep _ (by decide)).trans hb, (keep _ (by decide)).trans hnb⟩,
    hc.trans hecur, hlen, hw, (keep _ (by decide)).trans hrc, (keep _ (by decide)).trans hs,
    (keep _ (by decide)).trans hdepth, (keep _ (by decide)).trans hrb,
    (keep _ (by decide)).trans hre, (keep _ (by decide)).trans hlev, ?_, ?_⟩
  · cases r with
    | full => trivial
    | pivot P => exact (keep _ (by decide)).trans hmat
  · intro i j hi
    rw [above _ (by have := stack_lo r; omega)]
    exact hstk i j hi

private theorem node_keeps_prefix {x : Instance} {r : Route x} {p : List ℕ}
    {V : ℕ} {c c' : Config} (h : Agrees nodeCells V c c') :
    KeepsPrefix r p c c' := by
  intro a ha
  have := (Finset.mem_Ico.mp ha).1
  have := stack_lo r
  apply node_keep h
  omega

private theorem node_keeps_at_end {x : Instance} {r : Route x} {p : List ℕ} {k : ℕ} {c c' : Config}
    (h : Runs listingProgram x.input (2 ^ r.W - 1) nodeCells c k c')
    (hc : c'.current = c.current) (hf : SearchState r p c) :
    SearchState r p c' := by
  have ha := h.agrees k (Nat.le_refl _)
  rw [h.iterate] at ha
  exact node_keeps (fun _ => node_keep ha) hc hf

private theorem node_positions {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (hf : SearchState r p c) :
    c.mem Reg.rowBase = position r p.length 0 ∧ c.mem Reg.rowCells = (2 * x.n : ℕ) ∧
    c.mem Reg.stackBase = (r.stack : ℤ) ∧ c.mem Reg.searchRows = (r.rows : ℤ) := by
  refine ⟨?_, ?_, hf.2.2.2.2.2.1, hf.1.2.1⟩
  · simpa [position] using hf.2.2.2.2.2.2.2.1
  · simpa using hf.2.2.2.2.1

private theorem node_gram_load {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (hf : SearchState r p c) (i j : Fin r.rows) {d e v : ℕ} {off col : ℕ}
    (hpc : listingProgram[c.pc]? = some (gramLoad r v (offsets (gramBase r) off col)))
    (h₁ : c.mem off = ((i.val * r.rows : ℕ) : ℤ)) (h₂ : c.mem col = (j.val : ℤ))
    (hv : v ∈ nodeCells) (hv' : v ≤ 1024) (hoff : off ≤ 1024) (hcol : col ≤ 1024)
    (hd : d = gramBase r + i.val * r.rows + j.val)
    (he : e = 2 ^ r.W - 1)
    {Q : ℕ → Config → Prop}
    (next : Wp listingProgram x.input e nodeCells
      { c.write v (r.gram i j) with pc := c.pc + 1 } (fun t c' => Q (t + 1) c')) :
    Wp listingProgram x.input e nodeCells c Q := by
  have hwidth := node_address_caps r
  have hval := (node_value_caps r).2.2.2
  have hg := (Instructions.entry_le r.gram i j).trans hval
  have hlo : -(e : ℤ) ≤ r.gram i j := by omega
  have hhi : r.gram i j ≤ e := by omega
  have hprod := Nat.mul_le_mul_right r.rows i.isLt.le
  have hj := j.isLt
  have hreg (k : ℕ) (hk : k ≤ 1024) : (k : ℤ) ≤ e := by omega
  -- The two instructions use the same row-major offset.
  cases r with
  | full =>
    have hd' : d = 4 + i.val * x.t + j.val := hd
    have hentry : x.input d = x.G i j := by rw [hd']; exact inputArray_gram _ _ _ _ _ _
    refine Wp.loadInput (a := d) hpc ?_ ?_ hv ?_
    · simp [Address.val, h₁, h₂, hd', Route.rows, gramBase]
    · change x.G i j ≤ e at hhi
      change -(e : ℤ) ≤ x.G i j at hlo
      change i.val * x.t ≤ x.t * x.t at hprod
      change j.val < x.t at hj
      change 1024 + _ + _ + 4 * (x.t * x.t) + 4 * x.t + _ ≤ _ at hwidth
      fits [offsets, gramBase, h₁, h₂, hentry, Route.rows]
    · rwa [hentry]
  | pivot P =>
    have hd' : d = pivotGramBase + i.val * P.r + j.val := hd
    have hG : HoldsPivotGram P c := hf.1.1.2.2.2.2
    have hentry : c.mem d = x.G (P.row i) (P.row j) := by
      rw [hd', Nat.mul_comm i.val P.r]; exact hG i j
    refine Wp.load (a := d) hpc ?_ ?_ hv ?_
    · simp [Address.val, h₁, h₂, hd', Route.rows, gramBase]
    · change x.G (P.row i) (P.row j) ≤ e at hhi
      change -(e : ℤ) ≤ x.G (P.row i) (P.row j) at hlo
      change i.val * P.r ≤ P.r * P.r at hprod
      change j.val < P.r at hj
      change 1024 + _ + _ + 4 * (P.r * P.r) + 4 * P.r + _ ≤ _ at hwidth
      change d = 128 + i.val * P.r + j.val at hd'
      fits [offsets, gramBase, h₁, h₂, hentry, Route.rows, pivotGramBase]
    · rwa [hentry]

open Reg

local macro "node_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| fits [Reg.rowCells, Reg.rowBase, Reg.stackBase, Reg.depth, Reg.searchRows,
    Reg.newestRow, Reg.newestBase, Reg.firstAddress, Reg.trial, Reg.oldRow, Reg.oldBase,
    Reg.newestOffset, Reg.oldOffset, Reg.dotProduct, Reg.secondAddress, Reg.factor,
    offset, offsets, nodeCells, $ts,*])

local macro "node_ins" r:term ", " j:term : term =>
  `(node_fetch $r (j := $j) (by decide) rfl)

private theorem route_body_cap {x : Instance} (r : Route x) : r.bodyAt + 78 ≤ 1024 := by
  cases r with
  | full =>
    change fullSearchAt + Code.Search.fullStart.length + 78 ≤ 1024
    simp only [fullSearchAt_eq]
    decide
  | pivot P =>
    change pivotSearchAt + Code.Search.pivotStart.length + 78 ≤ 1024
    simp only [pivotSearchAt_eq]
    decide

private def KeepsPair (c c' : Config) : Prop :=
  ∀ a, a = 37 ∨ a = 38 ∨ 41 ≤ a ∧ a ≤ 44 → c'.mem a = c.mem a

private theorem node_dot_step {x : Instance} {r : Route x} {p : List ℕ} (i j : Fin r.rows)
    (hi : i.val + 1 = p.length) (hj : j.val < p.length) (k : ℕ) (hk : k < x.n)
    (c : Config) (hp : c.pc = Code.Search.dotCoordinate r.bodyAt) (hf : SearchState r p c)
    (h₁ : c.mem firstAddress = position r i.val k)
    (h₂ : c.mem secondAddress = position r j.val k)
    (h₃ : c.mem dotProduct = dotPrefix r (decode r.E r.rows x.n p) i j k) :
    NodeRun r c fun t c' => t = 7 ∧
      c'.pc = (if k + 1 < x.n then Code.Search.dotCoordinate r.bodyAt
        else Code.Search.comparePair r.bodyAt) ∧
      c'.mem firstAddress = position r i.val (k + 1) ∧
      c'.mem secondAddress = position r j.val (k + 1) ∧
      c'.mem dotProduct = dotPrefix r (decode r.E r.rows x.n p) i j (k + 1) ∧
      c'.current = c.current ∧ c'.records = c.records ∧ KeepsPair c c' := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 25 at hp
  subst pc
  let A := decode r.E r.rows x.n p
  let v := nodeDigit r A i k
  let w := nodeDigit r A j k
  let s := dotPrefix r A i j k
  let z := dotPrefix r A i j (k + 1)
  let a := position r i.val k
  let b := position r j.val k
  let a' := position r i.val (k + 1)
  let b' := position r j.val (k + 1)
  let V := 2 ^ r.W - 1
  have hrb : M rowBase = (position r p.length 0 : ℤ) := (node_positions hf).1
  rw [← hi, ← position_end] at hrb
  have hn₁ : M (a+1) = v := stack_digit r hf i (by omega) k hk
  have hn₂ : M (b+1) = w := stack_digit r hf j hj k hk
  have h₁' : M firstAddress = (a : ℤ) := h₁
  have h₂' : M secondAddress = (b : ℤ) := h₂
  have h₃' : M dotProduct = s := h₃
  have hs' : s + v * w = z := (dotPrefix_add r A i j k).symm
  have hpos₁ : (a : ℤ) + 2 = a' := position_succ r i.val k
  have hpos₂ : (b : ℤ) + 2 = b' := position_succ r j.val k
  have hv : v.natAbs ≤ V := (digit_abs r p i k).trans (node_value_caps r).1
  have hw : w.natAbs ≤ V := (digit_abs r p j k).trans (node_value_caps r).1
  have hmul : (v*w).natAbs ≤ V := (digit_product r p i j k).trans (node_value_caps r).2.1
  have hs : s.natAbs ≤ V := (dotPrefix_abs r p i j k).trans
    ((Nat.mul_le_mul_right _ hk.le).trans (node_value_caps r).2.2.1)
  have hz : z.natAbs ≤ V := (dotPrefix_abs r p i j (k+1)).trans
    ((Nat.mul_le_mul_right _ hk).trans (node_value_caps r).2.2.1)
  have haddress := node_address_caps r
  have hlabel : Code.Search.dotCoordinate r.bodyAt ≤ 1024 := by
    have := route_body_cap r; unfold Code.Search.dotCoordinate; omega
  have h1024 : 1024 ≤ V := by dsimp [V]; omega
  have hA : a ≤ r.stack + 2 * (r.rows * x.n) := position_bound r i.isLt hk.le
  have hB : b ≤ r.stack + 2 * (r.rows * x.n) := position_bound r j.isLt hk.le
  have hA' : a' ≤ r.stack + 2 * (r.rows * x.n) := position_bound r i.isLt hk
  have hB' : b' ≤ r.stack + 2 * (r.rows * x.n) := position_bound r j.isLt hk
  have hEnd : position r i.val x.n ≤ r.stack + 2 * (r.rows * x.n) :=
    position_bound r i.isLt (Nat.le_refl _)
  have hg : (40 : ℕ) ≠ b + 1 := by have := stack_lo r; dsimp [b, position]; omega
  have hg' : b + 1 ≠ (40 : ℕ) := Ne.symm hg
  have hcmp : ((a' : ℤ) < (position r i.val x.n : ℤ)) ↔ k + 1 < x.n := by
    dsimp [a', position]; omega
  refine Wp.load (a := a + 1) (node_ins r, 25) (by simp [Address.val, h₁', add_comm])
    (by node_fit [h₁', hn₁, V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.load (a := b + 1) (node_ins r, 26) (by simp [Address.val, h₂', add_comm])
    (by node_fit [h₂', hn₂, hg', V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := v * w) (node_ins r, 27)
    (by simp [ArithOp.apply, hn₁, hn₂, hg']) (by node_fit [hn₁, hn₂, hg', V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := z) (node_ins r, 28)
    (by simp [ArithOp.apply, h₃', hs']) (by node_fit [h₃', V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := (a' : ℤ)) (node_ins r, 29)
    (by simp [ArithOp.apply, h₁', hpos₁]) (by node_fit [h₁', V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := (b' : ℤ)) (node_ins r, 30)
    (by simp [ArithOp.apply, h₂', hpos₂]) (by node_fit [h₂', V]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.jumpIf (node_ins r, 31) (by node_fit [hrb, V]) ?_
  refine Wp.done ⟨rfl, by simp [Comparison.holds, hrb, hcmp, Code.Search.comparePair],
    by simp [a'], by simp [b'], by simp [z, A], rfl, rfl, ?_⟩
  intro a ha
  have hn₁ : a ≠ (39 : ℕ) := by omega
  have hn₂ : a ≠ (40 : ℕ) := by omega
  have hn₃ : a ≠ (45 : ℕ) := by omega
  have hn₄ : a ≠ (46 : ℕ) := by omega
  have hn₅ : a ≠ (47 : ℕ) := by omega
  simp [hn₁, hn₂, hn₃, hn₄, hn₅]

private theorem node_dot_loop {x : Instance} {r : Route x} {p : List ℕ} (i j : Fin r.rows)
    (hi : i.val + 1 = p.length) (hj : j.val < p.length) (k : ℕ) (hk : k < x.n)
    (c : Config) (hp : c.pc = Code.Search.dotCoordinate r.bodyAt) (hf : SearchState r p c)
    (h₁ : c.mem firstAddress = position r i.val k) (h₂ : c.mem secondAddress = position r j.val k)
    (h₃ : c.mem dotProduct = dotPrefix r (decode r.E r.rows x.n p) i j k) :
    NodeRun r c fun t c' => t ≤ 7 * (x.n-k) ∧ c'.pc = Code.Search.comparePair r.bodyAt ∧
      c'.mem dotProduct = rowGram (decode r.E r.rows x.n p) i j ∧
      c'.current = c.current ∧ c'.records = c.records ∧ KeepsPair c c' := by
  obtain ⟨t, b, run, rfl, hpc, hb₁, hb₂, hb₃, hbcur, hbrec, hbk⟩ :=
    node_dot_step i j hi hj k hk c hp hf h₁ h₂ h₃
  by_cases h : k + 1 < x.n
  · rw [ite_eq_left h] at hpc
    obtain ⟨t', c', run', ht', hpc', hdot, hcur', hrec', hkeep'⟩ :=
      node_dot_loop i j hi hj (k+1) h b hpc (node_keeps_at_end run hbcur hf) hb₁ hb₂ hb₃
    exact ⟨_, c', run.trans run', by omega, hpc', hdot, hcur'.trans hbcur, hrec'.trans hbrec,
      fun a ha => (hkeep' a ha).trans (hbk a ha)⟩
  · rw [ite_eq_right h] at hpc
    have he : k + 1 = x.n := by omega
    rw [he, dotPrefix_eq] at hb₃
    exact ⟨_, b, run, by omega, hpc, hb₃, hbcur, hbrec, hbk⟩
termination_by x.n - k
decreasing_by omega

private structure PairRegs {x : Instance} (r : Route x) (i j : Fin r.rows) (c : Config) : Prop where
  newest : c.mem newestRow = i.val
  newBase : c.mem newestBase = position r i.val 0
  older : c.mem oldRow = j.val
  olderBase : c.mem oldBase = position r j.val 0
  newOffset : c.mem newestOffset = (i.val * r.rows : ℕ)
  olderOffset : c.mem oldOffset = (j.val * r.rows : ℕ)

private theorem PairRegs.keep {x : Instance} {r : Route x} {i j : Fin r.rows} {c c' : Config}
    (h : PairRegs r i j c) (hkeep : KeepsPair c c') : PairRegs r i j c' :=
  ⟨(hkeep _ (by decide)).trans h.newest, (hkeep _ (by decide)).trans h.newBase,
    (hkeep _ (by decide)).trans h.older, (hkeep _ (by decide)).trans h.olderBase,
    (hkeep _ (by decide)).trans h.newOffset, (hkeep _ (by decide)).trans h.olderOffset⟩

private theorem node_pair_start {x : Instance} {r : Route x} {p : List ℕ}
    (i j : Fin r.rows) (hi : i.val + 1 = p.length) (hj : j.val < p.length)
    (c : Config) (hpc : c.pc = Code.Search.testPair r.bodyAt) (hf : SearchState r p c)
    (h : PairRegs r i j c) :
    NodeRun r c fun t c' => t ≤ 4 + 7*x.n ∧ c'.pc = Code.Search.comparePair r.bodyAt ∧
      c'.mem dotProduct = rowGram (decode r.E r.rows x.n p) i j ∧
      c'.current = c.current ∧ c'.records = c.records ∧ PairRegs r i j c' := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 21 at hpc
  subst pc
  have haddr := node_address_caps r
  have hlabel : Code.Search.comparePair r.bodyAt ≤ 1024 := by
    have := route_body_cap r
    unfold Code.Search.comparePair
    omega
  have h₁ := position_bound r i.isLt (k := 0) (Nat.zero_le _)
  have h₂ := position_bound r j.isLt (k := 0) (Nat.zero_le _)
  have h₃ := position_bound r i.isLt (k := x.n) (Nat.le_refl _)
  have hm₁ : M newestBase = position r i.val 0 := h.newBase
  have hm₂ : M oldBase = position r j.val 0 := h.olderBase
  have hm₃ : M rowBase = position r i.val x.n := by
    rw [position_end, hi]
    exact (node_positions hf).1
  have he : (position r i.val 0 : ℤ) = position r i.val x.n ↔ x.n = 0 := by
    unfold position
    omega
  refine Wp.assign (node_ins r, 21) (by node_fit []) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.assign (node_ins r, 22) (by node_fit [hm₁]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.assign (node_ins r, 23) (by node_fit [hm₂]) (by node_fit []) ?_
  simp only [Config.write]
  by_cases hz : x.n = 0
  · refine Wp.jumpIf_pos (node_ins r, 24) (by simp [Comparison.holds, hm₁, hm₃, hz])
      (by node_fit [hm₁, hm₃]) ?_
    refine Wp.done ⟨by omega, rfl, ?_, rfl, rfl, ?_⟩
    · have hz' : dotPrefix r (decode r.E r.rows x.n p) i j x.n = 0 := by
        unfold dotPrefix
        simp [hz]
      have he' := (dotPrefix_eq r (decode r.E r.rows x.n p) i j).symm.trans hz'
      simpa using he'.symm
    · exact h.keep (by intro a ha; simp (disch := omega) only [Function.update_of_ne,
        Reg.secondAddress, Reg.firstAddress, Reg.dotProduct])
  · refine Wp.jumpIf_neg (node_ins r, 24) (by simp [Comparison.holds, hm₁, hm₃, he, hz])
      (by node_fit [hm₁, hm₃]) ?_
    let c₀ : Config := ⟨r.bodyAt+25,
      Function.update (Function.update (Function.update M Reg.dotProduct 0) firstAddress
        (position r i.val 0)) secondAddress (position r j.val 0),
      insert secondAddress (insert firstAddress (insert Reg.dotProduct written)), records, current⟩
    have hf₀ : SearchState r p c₀ := by
      refine node_keeps
        (c := ⟨r.bodyAt+21, M, written, records, current⟩) (c' := c₀) ?_ rfl hf
      intro a ha
      simp (disch := omega) only [c₀, Function.update_of_ne,
        Reg.secondAddress, Reg.firstAddress, Reg.dotProduct]
    have hkeep₀ : KeepsPair ⟨r.bodyAt+21, M, written, records, current⟩ c₀ := by
      intro a ha
      simp (disch := omega) only [c₀, Function.update_of_ne,
        Reg.secondAddress, Reg.firstAddress, Reg.dotProduct]
    have hloop := node_dot_loop i j hi hj 0 (Nat.pos_of_ne_zero hz) c₀ rfl hf₀
      (by simp [c₀]) (by simp [c₀]) (by simp [c₀, dotPrefix])
    have hrun := hloop.mono (fun t d ⟨ht, hp, hd, hcur, hrec, hkeep⟩ =>
      And.intro (by omega : t + 1 + 1 + 1 + 1 ≤ 4 + 7*x.n)
        (show d.pc = Code.Search.comparePair r.bodyAt ∧
          d.mem Reg.dotProduct = rowGram (decode r.E r.rows x.n p) i j ∧
          d.current = current ∧ d.records = records ∧ PairRegs r i j d from
          ⟨hp, hd, hcur, hrec, (h.keep hkeep₀).keep hkeep⟩))
    simpa [c₀, hm₁, hm₂] using hrun

private theorem node_read_gram {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (hf : SearchState r p c) (i j : Fin r.rows) {off col : ℕ}
    (hpc : listingProgram[c.pc]? = some (gramLoad r factor (offsets (gramBase r) off col)))
    (h₁ : c.mem off = ((i.val * r.rows : ℕ) : ℤ)) (h₂ : c.mem col = (j.val : ℤ))
    (hoff : off ≤ 1024) (hcol : col ≤ 1024) :
    NodeRun r c fun t c' => t = 1 ∧ c' = { c.write factor (r.gram i j) with pc := c.pc + 1 } := by
  exact node_gram_load hf i j hpc h₁ h₂ (by decide) (by decide) hoff hcol rfl rfl
    (Wp.done ⟨rfl, rfl⟩)

private def PairMatches {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i j : Fin r.rows) : Prop :=
  rowGram A i j = r.gram i j ∧ rowGram A i j = r.gram j i

private theorem node_pair_compare {x : Instance} {r : Route x} {p : List ℕ}
    (i j : Fin r.rows) (c : Config) (hpc : c.pc = Code.Search.comparePair r.bodyAt)
    (hf : SearchState r p c) (hregs : PairRegs r i j c)
    (hs : c.mem dotProduct = rowGram (decode r.E r.rows x.n p) i j) :
    NodeRun r c fun t c' => t ≤ 4 ∧
      (PairMatches r (decode r.E r.rows x.n p) i j → c'.pc = r.bodyAt + 36) ∧
      (¬ PairMatches r (decode r.E r.rows x.n p) i j →
        c'.pc = Code.Search.returnToParent r.bodyAt) ∧
      c'.current = c.current ∧ c'.records = c.records ∧ PairRegs r i j c' := by
  let s := rowGram (decode r.E r.rows x.n p) i j
  let g₁ := r.gram i j
  let g₂ := r.gram j i
  have hs' : c.mem dotProduct = s := hs
  have hV := node_value_caps r
  have htime := node_address_caps r
  have hl : Code.Search.returnToParent r.bodyAt ≤ 1024 :=
    (Nat.add_le_add_left (by decide : 71 ≤ 78) _).trans (route_body_cap r)
  have hb₁ := (Instructions.entry_le r.gram i j).trans hV.2.2.2
  have hb₂ := (Instructions.entry_le r.gram j i).trans hV.2.2.2
  have hbs : s.natAbs ≤ 2 ^ r.W - 1 := by
    dsimp [s]; rw [← dotPrefix_eq]
    exact (dotPrefix_abs r p i j x.n).trans hV.2.2.1
  obtain ⟨t, b, run, rfl, rfl⟩ := node_read_gram hf i j
    (by rw [hpc]; exact node_ins r, 32) hregs.newOffset hregs.older (by decide) (by decide)
  by_cases he₁ : s = g₁
  · let b := { c.write factor g₁ with pc := c.pc + 2 }
    have hflag : Comparison.ne.holds (reg dotProduct |>.val x.input (c.write factor g₁).mem)
        (reg factor |>.val x.input (c.write factor g₁).mem) = false := by
      simp [Config.write, Comparison.holds, hs', he₁, g₁]
    have hrun : NodeRun r c fun k c' => k = 2 ∧ c' = b := by
      refine ⟨1 + 1, b, run.trans ?_, rfl, rfl⟩
      have z : NodeRun r { c.write factor g₁ with pc := c.pc + 1 } fun k c' => k = 1 ∧ c' = b := by
        refine Wp.jumpIf_neg (by simp only [hpc]; exact node_ins r, 33) hflag
          (by node_fit [Config.write, hs', g₁]) ?_
        exact Wp.done ⟨rfl, rfl⟩
      obtain ⟨u, _, hu, rfl, rfl⟩ := z
      exact hu
    obtain ⟨u, _, hrun, rfl, rfl⟩ := hrun
    have hf' := node_keeps_at_end hrun (by rfl) hf
    have hbnew : b.mem newestRow = i.val := by simpa [b, Config.write] using hregs.newest
    have hboff : b.mem oldOffset = (j.val * r.rows : ℕ) := by
      simpa [b, Config.write] using hregs.olderOffset
    obtain ⟨u, d, hread, rfl, rfl⟩ := node_read_gram hf' j i
      (by change listingProgram[c.pc + 2]? = _; rw [hpc]; exact node_ins r, 34) hboff hbnew
      (by decide) (by decide)
    have hnext : NodeRun r { b.write factor g₂ with pc := b.pc + 1 } fun k c' =>
        k = 1 ∧ (PairMatches r (decode r.E r.rows x.n p) i j → c'.pc = r.bodyAt+36) ∧
          (¬ PairMatches r (decode r.E r.rows x.n p) i j →
            c'.pc = Code.Search.returnToParent r.bodyAt) ∧
          c'.current = c.current ∧ c'.records = c.records ∧ PairRegs r i j c' := by
      refine Wp.jumpIf (by change listingProgram[c.pc + 2 + 1]? = _; rw [hpc]; exact node_ins r, 35)
        (by node_fit [b, Config.write, hs', g₂]) ?_
      refine Wp.done ⟨rfl, ?_, ?_, rfl, rfl, ?_⟩
      · intro hc
        have he₂ : s = g₂ := hc.2
        simp [Comparison.holds, Config.write, b, hs', he₂, g₂, hpc, Code.Search.comparePair]
      · intro hc
        have he₂ : s ≠ g₂ := fun he₂ => hc ⟨he₁, he₂⟩
        simp [Comparison.holds, Config.write, b, hs', he₂, g₂]
      · apply hregs.keep
        intro a ha
        have ha' : a ≠ (47 : ℕ) := by omega
        simp [b, Config.write, ha']
    obtain ⟨k, c', run', rfl, hp', hn', hcur, hrec, hregs'⟩ := hnext
    exact ⟨_, c', (hrun.trans hread).trans run', by omega, hp', hn', hcur, hrec, hregs'⟩
  · have hnext : NodeRun r { c.write factor g₁ with pc := c.pc + 1 } fun t c' =>
        t = 1 ∧ c'.pc = Code.Search.returnToParent r.bodyAt ∧ c'.current = c.current ∧
          c'.records = c.records ∧ PairRegs r i j c' := by
      refine Wp.jumpIf_pos (by simp only [hpc]; exact node_ins r, 33)
        (by simp [Comparison.holds, Config.write, hs', he₁, g₁])
        (by node_fit [Config.write, hs', g₁]) ?_
      refine Wp.done ⟨rfl, rfl, rfl, rfl, hregs.keep ?_⟩
      intro a ha
      have ha' : a ≠ (47 : ℕ) := by omega
      simp [Config.write, ha']
    obtain ⟨k, c', run', rfl, hp', hcur, hrec, hregs'⟩ := hnext
    exact ⟨_, c', run.trans run', by omega, fun hp => (he₁ hp.1).elim,
      fun _ => hp', hcur, hrec, hregs'⟩

private theorem node_pair_next {x : Instance} {r : Route x} {p : List ℕ}
    (i j : Fin r.rows) (hj : j.val < i.val) (c : Config) (hpc : c.pc = r.bodyAt + 36)
    (hf : SearchState r p c) (h : PairRegs r i j c) :
    NodeRun r c fun t c' => t = 4 ∧
      c'.pc = (if j.val + 1 < i.val then Code.Search.testPair r.bodyAt
        else Code.Search.testedNode r.bodyAt) ∧
      PairRegs r i ⟨j.val + 1, (Nat.succ_le_of_lt hj).trans_lt i.isLt⟩ c' ∧
      c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 36 at hpc
  subst pc
  have haddr := node_address_caps r
  have hlabel : Code.Search.testPair r.bodyAt ≤ 1024 := by
    have := route_body_cap r
    unfold Code.Search.testPair
    omega
  have hji := i.isLt
  have h₁ := position_bound r j.isLt (k := 0) (Nat.zero_le _)
  have h₂ := position_bound r (i := j.val + 1)
    ((Nat.succ_le_of_lt hj).trans_lt i.isLt) (k := 0) (Nat.zero_le _)
  have h₃ := Nat.mul_le_mul_right r.rows (j.isLt.le)
  have h₄ := Nat.mul_le_mul_right r.rows (show j.val + 1 ≤ r.rows by omega)
  rw [Nat.add_mul] at h₄
  have hrow : M oldRow = (j.val : ℤ) := h.older
  have hnew : M newestRow = (i.val : ℤ) := h.newest
  have hoff : M oldOffset = (j.val * r.rows : ℕ) := h.olderOffset
  have hbase : M oldBase = (position r j.val 0 : ℤ) := h.olderBase
  have hrs : M searchRows = r.rows := (node_positions hf).2.2.2
  have hrc : M rowCells = (2 * x.n : ℕ) := (node_positions hf).2.1
  have hbase' : (position r j.val 0 : ℤ) + (2 * x.n : ℕ) = position r (j.val+1) 0 := by
    rw [← position_end]
    simp [position, Nat.cast_add]; ring
  have hcmp : ((j.val : ℤ) + 1 < (i.val : ℤ)) ↔ j.val + 1 < i.val := by omega
  refine Wp.compute (v := (j.val : ℤ)+1) (node_ins r, 36)
    (by simp [ArithOp.apply, hrow]) (by node_fit [hrow]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := ((j.val+1)*r.rows : ℕ)) (node_ins r, 37)
    (by simp [ArithOp.apply, hoff, hrs, Nat.add_mul])
    (by node_fit [hoff, hrs, Nat.add_mul, Nat.cast_add]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := (position r (j.val+1) 0 : ℤ)) (node_ins r, 38)
    (by simpa [ArithOp.apply, hbase, hrc] using congrArg some hbase')
    (by node_fit [hbase, hrc]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.jumpIf (node_ins r, 39) (by node_fit [hnew]) ?_
  refine Wp.done ⟨rfl, by simp [Comparison.holds, hnew, hcmp, Code.Search.testedNode], ?_, rfl, rfl⟩
  exact ⟨by simpa using h.newest, by simpa using h.newBase, by simp, by simp,
    by simpa using h.newOffset, by simp⟩

private def PairsFrom {x : Instance} (r : Route x) (A : ZMat r.rows x.n) (i : Fin r.rows)
    (j : ℕ) : Prop :=
  ∀ a : Fin r.rows, j ≤ a.val → a.val < i.val → PairMatches r A i a

private theorem node_pairs_from {x : Instance} {r : Route x} {p : List ℕ}
    (i j : Fin r.rows) (hi : i.val + 1 = p.length) (hj : j.val < i.val) (c : Config)
    (hc : c.pc = Code.Search.testPair r.bodyAt) (hf : SearchState r p c)
    (hr : PairRegs r i j c) :
    NodeRun r c fun t c' => t ≤ (13 + 7 * x.n) * (i.val - j.val) ∧
      (PairsFrom r (decode r.E r.rows x.n p) i j.val → c'.pc = Code.Search.testedNode r.bodyAt) ∧
      (¬ PairsFrom r (decode r.E r.rows x.n p) i j.val →
        c'.pc = Code.Search.returnToParent r.bodyAt) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  let A := decode r.E r.rows x.n p
  obtain ⟨t₁,b,run₁,ht₁,hbp,hbd,hbcur,hbrec,hbr⟩ :=
    node_pair_start i j hi (by omega) c hc hf hr
  have hbf := node_keeps_at_end run₁ hbcur hf
  obtain ⟨t₂,d,run₂,ht₂,hdp,hdn,hdcur,hdrec,hdr⟩ := node_pair_compare i j b hbp hbf hbr hbd
  have hdf := node_keeps_at_end run₂ hdcur hbf
  have hdiff : i.val - j.val = (i.val - (j.val + 1)) + 1 := by omega
  classical
  by_cases hmatch : PairMatches r A i j
  · obtain ⟨t₃,e,run₃,rfl,hep,her,hecur,herec⟩ := node_pair_next i j hj d (hdp hmatch) hdf hdr
    have hef := node_keeps_at_end run₃ hecur hdf
    have run := (run₁.trans run₂).trans run₃
    have hlocal : t₁ + t₂ + 4 ≤ 13 + 7*x.n := by omega
    have hcur := hecur.trans (hdcur.trans hbcur)
    have hrec := herec.trans (hdrec.trans hbrec)
    have hequiv : PairsFrom r A i j.val ↔ PairsFrom r A i (j.val+1) := by
      constructor
      · intro h k hk
        exact h k (by omega)
      · intro h k hk hk'
        by_cases he : k.val = j.val
        · rw [Fin.ext he]; exact hmatch
        · exact h k (by omega) hk'
    by_cases hnext : j.val + 1 < i.val
    · rw [ite_eq_left hnext] at hep
      let j' : Fin r.rows := ⟨j.val+1, (Nat.succ_le_of_lt hj).trans_lt i.isLt⟩
      obtain ⟨t₄,c',run₄,ht₄,hp',hn',hcur',hrec'⟩ := node_pairs_from i j' hi hnext e hep hef her
      refine ⟨_, c', run.trans run₄, ?_, fun hp => hp' (hequiv.mp hp),
        fun hn => hn' (fun h => hn (hequiv.mpr h)), hcur'.trans hcur, hrec'.trans hrec⟩
      rw [hdiff, Nat.mul_add, Nat.mul_one, Nat.add_comm ((13 + 7*x.n) * _)]
      exact Nat.add_le_add hlocal ht₄
    · rw [ite_eq_right hnext] at hep
      refine ⟨_, e, run, ?_, fun _ => hep, fun h => (h (hequiv.mpr ?_)).elim, hcur, hrec⟩
      · simpa [hdiff, show i.val - (j.val + 1) = 0 by omega] using hlocal
      · intro k hk hk'
        omega
  · refine ⟨_, d, run₁.trans run₂, ?_, fun hp => (hmatch (hp j (Nat.le_refl _) hj)).elim,
      fun _ => hdn hmatch, hdcur.trans hbcur, hdrec.trans hbrec⟩
    rw [hdiff, Nat.mul_add, Nat.mul_one]
    omega
termination_by i.val - j.val
decreasing_by omega

private theorem node_pairs_start {x : Instance} {r : Route x} {p : List ℕ}
    (i : Fin r.rows) (hi : i.val + 1 = p.length) (c : Config)
    (hpc : c.pc = Code.Search.startPairs r.bodyAt) (hf : SearchState r p c)
    (hnew : c.mem newestRow = i.val) (hbase : c.mem newestBase = position r i.val 0) :
    NodeRun r c fun t c' => t ≤ 5 + (13 + 7*x.n)*i.val ∧
      (PairsFrom r (decode r.E r.rows x.n p) i 0 → c'.pc = Code.Search.testedNode r.bodyAt) ∧
      (¬ PairsFrom r (decode r.E r.rows x.n p) i 0 → c'.pc = Code.Search.returnToParent r.bodyAt) ∧
      c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 16 at hpc
  subst pc
  have hi' := i.isLt
  have haddr := node_address_caps r
  have hlabel : Code.Search.testedNode r.bodyAt ≤ 1024 := by
    have := route_body_cap r
    unfold Code.Search.testedNode
    omega
  have hm : M newestRow = (i.val : ℤ) := hnew
  have hb : M newestBase = (position r i.val 0 : ℤ) := hbase
  by_cases hzero : i.val = 0
  · refine Wp.jumpIf_pos (node_ins r, 16) (by simp [Comparison.holds, hm, hzero])
      (by node_fit [hm]) ?_
    refine Wp.done ⟨by omega, fun _ => rfl, fun h => (h ?_).elim, rfl, rfl⟩
    intro a _ ha
    omega
  · refine Wp.jumpIf_neg (node_ins r, 16) (by simp [Comparison.holds, hm, hzero])
      (by node_fit [hm]) ?_
    let j : Fin r.rows := ⟨0, by omega⟩
    have hs : M stackBase = (r.stack : ℤ) := (node_positions hf).2.2.1
    have hr : M searchRows = (r.rows : ℤ) := (node_positions hf).2.2.2
    have hv := Nat.mul_le_mul_right r.rows hi'.le
    refine Wp.assign (node_ins r, 17) (by node_fit []) (by node_fit []) ?_
    simp only [Config.write]
    refine Wp.assign (node_ins r, 18) (by node_fit [hs]) (by node_fit []) ?_
    simp only [Config.write]
    refine Wp.compute (v := (i.val * r.rows : ℕ)) (node_ins r, 19)
      (by simp [ArithOp.apply, hm, hr]) (by node_fit [hm, hr, Nat.cast_mul]) (by node_fit []) ?_
    simp only [Config.write]
    refine Wp.assign (node_ins r, 20) (by node_fit []) (by node_fit []) ?_
    simp only [Config.write]
    let c₀ : Config := ⟨r.bodyAt+21,
      Function.update (Function.update (Function.update (Function.update M oldRow 0)
        oldBase (r.stack : ℤ)) newestOffset (i.val * r.rows : ℕ)) oldOffset 0,
      insert oldOffset (insert newestOffset (insert oldBase (insert oldRow written))),
      records, current⟩
    have hf₀ : SearchState r p c₀ := by
      refine node_keeps
        (c := ⟨r.bodyAt+16, M, written, records, current⟩) (c' := c₀) ?_ rfl hf
      intro a ha
      simp (disch := omega) only [c₀, Function.update_of_ne,
        Reg.oldOffset, Reg.newestOffset, Reg.oldBase, Reg.oldRow]
    have hrs : PairRegs r i j c₀ := ⟨by simpa [c₀] using hm, by simpa [c₀] using hb,
      by simp [c₀, j], by simp [c₀, j, position], by simp [c₀], by simp [c₀, j]⟩
    have hrun := node_pairs_from i j hi (by dsimp [j]; omega) c₀ rfl hf₀ hrs
    have hz := hrun.mono (fun t d ⟨ht, hpass, hfail, hcur, hrec⟩ =>
      (show t + 1 + 1 + 1 + 1 + 1 ≤ 5 + (13 + 7*x.n)*i.val ∧
        (PairsFrom r (decode r.E r.rows x.n p) i 0 → d.pc = Code.Search.testedNode r.bodyAt) ∧
        (¬ PairsFrom r (decode r.E r.rows x.n p) i 0 → d.pc = Code.Search.returnToParent r.bodyAt) ∧
        d.current = current ∧ d.records = records from
      ⟨by change t ≤ (13+7*x.n)*(i.val-0) at ht; rw [Nat.sub_zero] at ht; omega,
        hpass, hfail, hcur, hrec⟩))
    simpa [c₀, hs] using hz

private theorem node_letter_step {x : Instance} {r : Route x} {p : List ℕ}
    (i : Fin r.rows) (hi : i.val + 1 = p.length) (k : ℕ) (hk : k < x.n)
    (c : Config) (hpc : c.pc = Code.Search.testLetter r.bodyAt)
    (hf : SearchState r p c) (ha : c.mem firstAddress = position r i.val k) :
    NodeRun r c fun t c' => t ≤ 4 ∧
      c'.pc = (if nodeDigit r (decode r.E r.rows x.n p) i k = 0 then
        Code.Search.returnToParent r.bodyAt else if k + 1 < x.n then
          Code.Search.testLetter r.bodyAt else Code.Search.startPairs r.bodyAt) ∧
      (nodeDigit r (decode r.E r.rows x.n p) i k ≠ 0 →
        c'.mem firstAddress = position r i.val (k+1)) ∧
      c'.mem newestRow = c.mem newestRow ∧ c'.mem newestBase = c.mem newestBase ∧
      c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 12 at hpc
  subst pc
  let v := nodeDigit r (decode r.E r.rows x.n p) i k
  let a := position r i.val k
  let a' := position r i.val (k+1)
  have hv : M (a+1) = v := stack_digit r hf i (by omega) k hk
  have hvb := (digit_abs r p i k).trans (node_value_caps r).1
  change v.natAbs ≤ _ at hvb
  have hm : M firstAddress = (a : ℤ) := ha
  have hrb : M rowBase = position r i.val x.n := by
    rw [position_end, hi]
    exact (node_positions hf).1
  have haddr := node_address_caps r
  have hb₁ := position_bound r i.isLt hk.le
  have hb₂ := position_bound r i.isLt hk
  have hb₃ := position_bound r i.isLt (k := x.n) (Nat.le_refl _)
  have he : (a : ℤ) + 2 = a' := position_succ r i.val k
  have hcmp : ((a' : ℤ) < position r i.val x.n) ↔ k + 1 < x.n := by dsimp [a', position]; omega
  have hret : Code.Search.returnToParent r.bodyAt ≤ 1024 :=
    (Nat.add_le_add_left (by decide : 71 ≤ 78) _).trans (route_body_cap r)
  have hletter : Code.Search.testLetter r.bodyAt ≤ 1024 :=
    (Nat.add_le_add_left (by decide : 12 ≤ 78) _).trans (route_body_cap r)
  refine Wp.load (a := a+1) (node_ins r, 12) (by simp [Address.val, hm, add_comm])
    (by node_fit [hm, hv, a]) (by node_fit []) ?_
  simp only [Config.write]
  by_cases hz : v = 0
  · refine Wp.jumpIf_pos (node_ins r, 13) (by simp [Comparison.holds, hv, hz])
      (by node_fit [hv]) ?_
    refine Wp.done ⟨by omega, ?_, ?_, by simp, by simp, rfl, rfl⟩
    · change _ = (if v = 0 then _ else _)
      simp [hz]
    · intro hn; exact (hn hz).elim
  · refine Wp.jumpIf_neg (node_ins r, 13) (by simp [Comparison.holds, hv, hz])
      (by node_fit [hv]) ?_
    refine Wp.compute (v := (a' : ℤ)) (node_ins r, 14)
      (by simp [ArithOp.apply, hm, he]) (by node_fit [hm, a, a']) (by node_fit []) ?_
    simp only [Config.write]
    refine Wp.jumpIf (node_ins r, 15) (by node_fit [hrb, a']) ?_
    refine Wp.done ⟨by omega, ?_, by simp [a'], by simp, by simp, rfl, rfl⟩
    change _ = (if v = 0 then _ else _)
    simp [Comparison.holds, hrb, hcmp, hz, Code.Search.startPairs]

private def LettersFrom {x : Instance} (r : Route x) (A : ZMat r.rows x.n)
    (i : Fin r.rows) (k : ℕ) : Prop :=
  ∀ a, k ≤ a → a < x.n → nodeDigit r A i a ≠ 0

private theorem node_letters_from {x : Instance} {r : Route x} {p : List ℕ}
    (i : Fin r.rows) (hi : i.val + 1 = p.length) (k : ℕ) (hk : k < x.n)
    (c : Config) (hpc : c.pc = Code.Search.testLetter r.bodyAt)
    (hf : SearchState r p c) (ha : c.mem firstAddress = position r i.val k) :
    NodeRun r c fun t c' => t ≤ 4 * (x.n-k) ∧
      (LettersFrom r (decode r.E r.rows x.n p) i k → c'.pc = Code.Search.startPairs r.bodyAt) ∧
      (¬ LettersFrom r (decode r.E r.rows x.n p) i k →
        c'.pc = Code.Search.returnToParent r.bodyAt) ∧
      c'.mem newestRow = c.mem newestRow ∧ c'.mem newestBase = c.mem newestBase ∧
      c'.current = c.current ∧ c'.records = c.records := by
  let A := decode r.E r.rows x.n p
  obtain ⟨t,b,run,ht,hp,hba,hbnew,hbbase,hbcur,hbrec⟩ := node_letter_step i hi k hk c hpc hf ha
  change b.pc = (if nodeDigit r A i k = 0 then _ else _) at hp
  by_cases hz : nodeDigit r A i k = 0
  · rw [ite_eq_left hz] at hp
    exact ⟨t, b, run, by omega, fun h => (h k (Nat.le_refl _) hk hz).elim, fun _ => hp,
      hbnew, hbbase, hbcur, hbrec⟩
  · rw [ite_eq_right hz] at hp
    have he : LettersFrom r A i k ↔ LettersFrom r A i (k+1) := by
      constructor
      · intro h a ha; exact h a (by omega)
      · intro h a ha hax
        by_cases hv : a = k
        · simpa [hv] using hz
        · exact h a (by omega) hax
    by_cases hn : k+1 < x.n
    · rw [ite_eq_left hn] at hp
      obtain ⟨t', c', run', ht', hp', hn', hnew', hbase', hcur', hrec'⟩ :=
        node_letters_from i hi (k+1) hn b hp (node_keeps_at_end run hbcur hf) (hba hz)
      exact ⟨_, c', run.trans run', by omega, fun h => hp' (he.mp h), fun h => hn' (h ∘ he.mpr),
        hnew'.trans hbnew, hbase'.trans hbbase, hcur'.trans hbcur, hrec'.trans hbrec⟩
    · rw [ite_eq_right hn] at hp
      refine ⟨t, b, run, by omega, fun _ => hp, fun h => (h (he.mpr ?_)).elim,
        hbnew, hbbase, hbcur, hbrec⟩
      intro a ha hax; omega
termination_by x.n-k
decreasing_by omega

private theorem node_letter_criterion {x : Instance} {r : Route x} (p : List ℕ) (w : ℕ)
    (i : Fin r.rows) (hi : i.val = p.length) (hd : x.D = .sign) :
    LettersFrom r (decode r.E r.rows x.n (w::p)) i 0 ↔ NewestLetters r w := by
  have h (a : ℕ) (ha : a < x.n) :
      nodeDigit r (decode r.E r.rows x.n (w::p)) i a = decodeRow r.E x.n w (Fin.rev ⟨a,ha⟩) := by
    rw [nodeDigit, dite_eq_left ha, decode_cons_new _ _ hi]
  constructor
  · intro hp _ j
    have hj := hp j.rev.val (Nat.zero_le _) j.rev.isLt
    rw [h _ j.rev.isLt, Fin.eta, Fin.rev_rev] at hj
    exact hj
  · intro hp a _ ha
    rw [h a ha]
    exact hp hd _

private theorem node_alphabet_position (D : Alphabet) : D.position = 0 ↔ D = .sign := by
  cases D <;> simp [Alphabet.position]

private theorem node_alphabet_value (D : Alphabet) : 0 ≤ D.position ∧ D.position ≤ 2 := by
  cases D <;> decide

private theorem node_letters_start {x : Instance} (r : Route x) (p : List ℕ) (w : ℕ)
    (i : Fin r.rows) (hi : i.val = p.length) (c : Config)
    (hpc : c.pc = Code.Search.testNode r.bodyAt) (hf : SearchState r (w::p) c) :
    NodeRun r c fun t c' => t ≤ 5 + 4*x.n ∧
      (NewestLetters r w → c'.pc = Code.Search.startPairs r.bodyAt) ∧
      (¬ NewestLetters r w → c'.pc = Code.Search.returnToParent r.bodyAt) ∧
      c'.mem newestRow = i.val ∧ c'.mem newestBase = position r i.val 0 ∧
      c'.current = c.current ∧ c'.records = c.records := by
  obtain ⟨pc, M, written, records, current⟩ := c
  change pc = r.bodyAt + 7 at hpc
  subst pc
  have haddr := node_address_caps r
  have hlabel : Code.Search.startPairs r.bodyAt ≤ 1024 :=
    (Nat.add_le_add_left (by decide : 16 ≤ 78) _).trans (route_body_cap r)
  have hi' : i.val + 1 = (w :: p).length := by simp [hi]
  have hid : M depth = ((i.val+1 : ℕ) : ℤ) := by
    rw [hi']
    exact hf.2.2.2.2.2.2.1
  have hrb : M rowBase = position r i.val x.n := by
    rw [position_end, hi']
    exact (node_positions hf).1
  have hrc : M rowCells = (2*x.n : ℕ) := (node_positions hf).2.1
  have h₀ := position_bound r i.isLt (k := 0) (Nat.zero_le _)
  have h₁ := position_bound r i.isLt (k := x.n) (Nat.le_refl _)
  have hh := i.isLt
  have hSub : (position r i.val x.n : ℤ) - (2*x.n : ℕ) = position r i.val 0 := by
    unfold position
    push_cast
    ring
  have hinput : x.input 2 = x.D.position := rfl
  obtain ⟨hDlo, hDhi⟩ := node_alphabet_value x.D
  refine Wp.compute (v := (i.val : ℤ)) (node_ins r, 7)
    (by simp [ArithOp.apply, hid]) (by node_fit [hid]) (by node_fit []) ?_
  simp only [Config.write]
  refine Wp.compute (v := (position r i.val 0 : ℤ)) (node_ins r, 8)
    (by simpa [ArithOp.apply, hrb, hrc] using congrArg some hSub)
    (by node_fit [hrb, hrc]) (by node_fit []) ?_
  simp only [Config.write]
  have hcmp : x.input 2 = 0 ↔ x.D = .sign := by
    rw [hinput, node_alphabet_position]
  by_cases hd : x.D = .sign
  · refine Wp.jumpIf_neg (node_ins r, 9) (by
        change decide (x.input 2 ≠ 0) = false
        simp only [ne_eq, hcmp, hd, not_true_eq_false, decide_false])
      (by node_fit [hinput]) ?_
    refine Wp.assign (node_ins r, 10) (by node_fit []) (by node_fit []) ?_
    simp only [Config.write]
    have hE : (position r i.val 0 : ℤ) = position r i.val x.n ↔ x.n = 0 := by
      unfold position
      omega
    by_cases hn : x.n = 0
    · refine Wp.jumpIf_pos (node_ins r, 11) (by simp [Comparison.holds, hrb, hn])
        (by node_fit [hrb]) ?_
      refine Wp.done ⟨by omega, fun _ => rfl, fun h => (h ?_).elim, by simp, by simp, rfl, rfl⟩
      intro _ j
      have := j.isLt
      omega
    · refine Wp.jumpIf_neg (node_ins r, 11) (by simp [Comparison.holds, hrb, hE, hn])
        (by node_fit [hrb]) ?_
      let c₀ : Config := ⟨r.bodyAt+12,
        Function.update (Function.update (Function.update M newestRow (i.val : ℤ))
          newestBase (position r i.val 0 : ℤ)) firstAddress (position r i.val 0 : ℤ),
        insert firstAddress (insert newestBase (insert newestRow written)), records, current⟩
      have hf₀ : SearchState r (w::p) c₀ := by
        refine node_keeps
          (c := ⟨r.bodyAt+7, M, written, records, current⟩) (c' := c₀) ?_ rfl hf
        intro a ha
        simp (disch := omega) only [c₀, Function.update_of_ne,
          Reg.firstAddress, Reg.newestBase, Reg.newestRow]
      have hrun := node_letters_from i hi' 0 (Nat.pos_of_ne_zero hn) c₀ rfl hf₀
        (by simp [c₀])
      have hiff := node_letter_criterion p w i hi hd
      have hrun' := hrun.mono (fun t d ⟨ht, hp, hn, hnew, hbase, hcur, hrec⟩ =>
        (show t + 1 + 1 + 1 + 1 + 1 ≤ 5 + 4*x.n ∧
          (NewestLetters r w → d.pc = Code.Search.startPairs r.bodyAt) ∧
          (¬ NewestLetters r w → d.pc = Code.Search.returnToParent r.bodyAt) ∧
          d.mem newestRow = i.val ∧ d.mem newestBase = position r i.val 0 ∧
          d.current = current ∧ d.records = records from
        ⟨by omega, hp ∘ hiff.mpr, fun h => hn (h ∘ hiff.mp),
          by simpa [c₀] using hnew, by simpa [c₀] using hbase, hcur, hrec⟩))
      simpa [c₀] using hrun'
  · refine Wp.jumpIf_pos (node_ins r, 9) (by
        change decide (x.input 2 ≠ 0) = true
        simp only [ne_eq, hcmp, hd, not_false_eq_true, decide_true])
      (by node_fit [hinput]) ?_
    exact Wp.done ⟨by omega, fun _ => rfl, fun h => (h (fun he => (hd he).elim)).elim,
      by simp, by simp, rfl, rfl⟩

private theorem node_accept {x : Instance} {r : Route x} {p : List ℕ} {c : Config}
    (hp : c.pc = Code.Search.testedNode r.bodyAt) (hf : SearchState r p c) :
    NodeRun r c fun t c' => t = 1 ∧ c'.current = c.current ∧ c'.records = c.records ∧
      c'.pc = (if p.length = r.rows then Code.Search.visitLeaf r.bodyAt
        else Code.Search.startScan r.bodyAt) := by
  have haddr := node_address_caps r
  have hlen := hf.2.2.1
  have hd := hf.2.2.2.2.2.2.1
  have hr := (node_positions hf).2.2.2
  have hl : Code.Search.visitLeaf r.bodyAt ≤ 1024 := route_body_cap r
  refine Wp.jumpIf (by rw [hp]; exact node_ins r, 40) (by node_fit [hd, hr]) ?_
  exact Wp.done ⟨rfl, rfl, rfl, by simp [Comparison.holds, hd, hr, hp, Code.Search.testedNode]⟩

theorem node_run {x : Instance} (r : Route x) (p : List ℕ) (w : ℕ) (c : Config)
    (hp : c.pc = Code.Search.testNode r.bodyAt) (hf : SearchState r (w::p) c) (hn : NewRow r p w) :
    NodeRun r c fun t c' =>
      t ≤ 12 + 4*x.n + p.length*(13+7*x.n) ∧
      c'.current = c.current ∧ c'.records = c.records ∧
      c'.pc = if prefixTestPasses r.E x.n x.D r.gram (w::p) then
        if p.length+1 = r.rows then Code.Search.visitLeaf r.bodyAt
        else Code.Search.startScan r.bodyAt
        else Code.Search.returnToParent r.bodyAt := by
  have hl : p.length < r.rows := by have := hf.2.2.1; simp only [List.length_cons] at this; omega
  let i : Fin r.rows := ⟨p.length, hl⟩
  let A := decode r.E r.rows x.n (w::p)
  have hiff : prefixTestPasses r.E x.n x.D r.gram (w::p) = true ↔
      NewestLetters r w ∧ PairsFrom r A i 0 := by
    rw [newest_row_test r p w hn hl]
    simp [NewestPairs, PairsFrom, PairMatches, i, A]
  obtain ⟨t₁,b,run₁,ht₁,hbp,hbn,hbr,hbb,hbc,hbre⟩ := node_letters_start r p w i rfl c hp hf
  by_cases hletters : NewestLetters r w
  · have hbf := node_keeps_at_end run₁ hbc hf
    obtain ⟨t₂,d,run₂,ht₂,hdp,hdn,hdc,hdre⟩ :=
      node_pairs_start i (by simp [i]) b (hbp hletters) hbf hbr hbb
    change t₂ ≤ 5 + (13+7*x.n)*p.length at ht₂
    by_cases hpairs : PairsFrom r A i 0
    · have hdf := node_keeps_at_end run₂ hdc hbf
      obtain ⟨t₃,e,run₃,rfl,hec,here,hep⟩ := node_accept (hdp hpairs) hdf
      have hPass := hiff.mpr ⟨hletters, hpairs⟩
      refine ⟨_, e, (run₁.trans run₂).trans run₃, ?_, hec.trans (hdc.trans hbc),
        here.trans (hdre.trans hbre), ?_⟩
      · rw [Nat.mul_comm p.length]
        omega
      · simpa [hPass] using hep
    · have hfail : prefixTestPasses r.E x.n x.D r.gram (w::p) = false := by
        cases he : prefixTestPasses r.E x.n x.D r.gram (w::p)
        · rfl
        · exact (hpairs (hiff.mp he).2).elim
      refine ⟨_, d, run₁.trans run₂, ?_, hdc.trans hbc, hdre.trans hbre, ?_⟩
      · rw [Nat.mul_comm p.length]
        omega
      · simpa [hfail] using hdn hpairs
  · have hfail : prefixTestPasses r.E x.n x.D r.gram (w::p) = false := by
      cases he : prefixTestPasses r.E x.n x.D r.gram (w::p)
      · rfl
      · exact (hletters (hiff.mp he).1).elim
    exact ⟨_, b, run₁, by omega, hbc, hbre, by simpa [hfail] using hbn hletters⟩

/-- The parent already passes and the newest row already has the target squared norm.
The node test checks the newest row against the alphabet. For each older row, it compares
the dot product to both corresponding Gram entries. It returns to the caller at the first
failed check. -/
theorem nodeTest_contract : NodeTestContract := by
  intro x r p w c hp hf hn
  dsimp only
  obtain ⟨k,c',run,ht,hcur,hrec,hpc⟩ := node_run r p w c hp hf hn
  have hbits : bits ((2 ^ r.W - 1 : ℕ) : ℤ) ≤ r.W := by
    change (2 ^ r.W - 1 : ℕ).size ≤ r.W
    exact Nat.size_le.mpr (by have := Nat.two_pow_pos r.W; omega)
  have hcard : nodeCells.card ≤ 25 := by decide
  have hS : space x.input x.size c + nodeCells.card * (bits ((2 ^ r.W - 1 : ℕ) : ℤ) + 1) ≤
      space x.input x.size c + 25 * (r.W + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul hcard (by omega)) _
  have hwithin := run.within (size := x.size) hS
  have hcost : k * (bits ((2 ^ r.W - 1 : ℕ) : ℤ) + 1)^2 ≤
      (r.W + 1)^2 * (charge r.rows x.n x.D (w::p) - outputWork (p.length+1) r.rows x.n) := by
    rw [Nat.mul_comm ((r.W + 1)^2)]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by omega) _)
    have hl : p.length < r.rows := by have := hf.2.2.1; simp only [List.length_cons] at this; omega
    have hk := ht.trans (node_count_bound r.rows x.n p.length x.D hl)
    simpa [charge] using hk
  have hag := run.agrees k (Nat.le_refl _)
  rw [run.iterate] at hag
  refine ⟨k,c',⟨hwithin.reach,hwithin.defined,hwithin.time_le.trans hcost,hwithin.space_le⟩,
    ?_, node_keeps (fun _ => node_keep hag) hcur hf, node_keeps_prefix hag, hrec,hpc⟩
  exact run.agrees

end HadamardCount.Listing.Machine
