/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.SearchRow
public import HadamardCount.Listing.Meter.MeterWidth

/-!
# The row scan with pruning and its charges

`scanRow` fills the entries of a row one at a time, last column first, trying the values of
`parts` and pruning a value whose square exceeds the remaining squared norm. It charges six
word instructions on entering a coordinate, twenty-four for each value tried and four for
the final test. Each active call holds twenty words, including the call for the final test.
`scanRow_spec` and `scanRoot` show
that it outputs what `visit` and `row` output, with at most `2 * scanFactor n * (2E+1)^n`
word instructions and `20(n+1)` words. `residual_fits` shows that the square of an entry and
the remaining squared norm fit the word width.
-/

public section


namespace HadamardCount.Listing.Search
open RowScan

private theorem scan_map {σ τ : Type} (k : ℕ) (f : ℕ → σ → σ) (g : ℕ → τ → τ)
    (π : σ → τ) (h : ∀ i a, π (f i a)=g i (π a)) (s : σ) : π (scan f k s)=scan g k
      (π s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact (ih (f k s)).trans (by rw [h]; rfl)

private theorem parts_map {σ τ : Type} (E : ℕ) (f : Part → σ → σ) (g : Part → τ → τ)
    (π : σ → τ) (h : ∀ p a, π (f p a)=g p (π a)) (s : σ) : π (parts E f s)=parts E g
      (π s) := by
  have hp := scan_map E (fun i => f (.positive i)) (fun i => g (.positive i)) π (fun i a =>
    h _ a) s
  have hn (a : σ) := scan_map E (fun i => f (.negative (E-1-i))) (fun i => g (.negative (E-1-i)))
    π (fun i b => h _ b) a
  unfold parts; rw [hn,h,hp]

private theorem scan_closed {σ : Type} (k : ℕ) (f : ℕ → σ → σ) (P : σ → Prop)
    (h : ∀ i a, P a → P (f i a)) (s : σ) (hs : P s) : P (scan f k s) := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => exact ih _ (h _ _ hs)

private theorem parts_closed {σ : Type} (E : ℕ) (f : Part → σ → σ) (P : σ → Prop)
    (h : ∀ p a, P a → P (f p a)) (s : σ) (hs : P s) : P (parts E f s) := by
  apply scan_closed (h:= fun i a => h (.negative (E-1-i)) a)
  apply h
  exact scan_closed E _ P (fun i a => h (.positive i) a) s hs

private theorem scan_charge {σ : Type} (k c : ℕ) (f : ℕ → σ → σ) (μ : σ → ℕ)
    (h : ∀ i a, μ (f i a)≤μ a+c) (s : σ) : μ (scan f k s)≤μ s+k*c := by
  induction k generalizing s with
  | zero => simp [scan]
  | succ k ih =>
    change μ (scan f k (f k s))≤_
    calc _ ≤ μ (f k s)+k*c := ih _
         _ ≤ (μ s+c)+k*c := Nat.add_le_add_right (h k s) _
         _ = _ := by rw [Nat.succ_mul]; omega

private theorem parts_charge {σ : Type} (E c : ℕ) (f : Part → σ → σ) (μ : σ → ℕ)
    (h : ∀ p a, μ (f p a)≤μ a+c) (s : σ) : μ (parts E f s)≤μ s+radix E*c := by
  let z := scan (fun i => f (.positive i)) E s
  have hp : μ z ≤ μ s+E*c := scan_charge E c _ μ (fun i a => h _ a) s
  have hn := scan_charge E c (fun i => f (.negative (E-1-i))) μ (fun i a => h _ a) (f .zero z)
  calc _ ≤ μ (f .zero z)+E*c := hn
       _ ≤ μ z+c+E*c := Nat.add_le_add_right (h _ _) _
       _ ≤ μ s+E*c+c+E*c := Nat.add_le_add_right (Nat.add_le_add_right hp c) _
       _ = _ := by unfold radix; ring

/-- The row scan of `k` remaining coordinates after the code `w` with remaining squared norm
`r`. Each value whose square is at most `r` extends the code and recurses with `r` less that
square, and a complete row goes to the output function when `r = 0`. The scan charges six
word instructions on entering a coordinate, twenty-four for each value tried and four for
the final test. Each active call holds twenty words, including the call for the final test. -/
@[expose] def scanRow {σ : Type} (E : ℕ) (emit : ℕ → σ → σ) : ℕ → ℕ → ℤ → σ →
    Charges σ
  | 0,w,r,s => ⟨if r=0 then emit w s else s,4,20⟩
  | k+1,w,r,s => if r<0 then ⟨s,6,20⟩ else
      parts E (fun p a => if p.value^2≤r then
        let z := scanRow E emit k (w*radix E+partDigit E p) (r-p.value^2) a.outputState
        ⟨z.outputState,a.ops+24+z.ops,max a.peak (20+z.peak)⟩
      else ⟨a.outputState,a.ops+24,a.peak⟩) ⟨s,6,20⟩

theorem scanRow_spec {σ : Type} (E : ℕ) (emit : ℕ → σ → σ)
    (k w : ℕ) (r : ℤ) (s : σ) :
    (scanRow E emit k w r s).outputState=visit E emit k w r s ∧
      (scanRow E emit k w r s).ops ≤ 2*depthOps E k ∧
      (scanRow E emit k w r s).peak ≤ 20*(k+1) := by
  induction k generalizing w r s with
  | zero => exact ⟨rfl,by change 4≤2*2; decide,by change 20≤20*(0+1); decide⟩
  | succ k ih =>
    by_cases hr : r<0
    · simp only [scanRow,visit,hr,ite_true,depthOps]; constructor
      · trivial
      · constructor <;> omega
    · let f (p : Part) (a : Charges σ) : Charges σ := if p.value^2≤r then
          let z := scanRow E emit k (w*radix E+partDigit E p) (r-p.value^2) a.outputState
          ⟨z.outputState,a.ops+24+z.ops,max a.peak (20+z.peak)⟩
        else ⟨a.outputState,a.ops+24,a.peak⟩
      let seed : Charges σ := ⟨s,6,20⟩
      have hs (p : Part) (a : Charges σ) : (f p a).outputState =
          if p.value^2≤r then visit E emit k (w*radix E+partDigit E p)
            (r-p.value^2) a.outputState else a.outputState := by
        by_cases h : p.value^2≤r
        · simpa only [f,h,ite_true] using (ih _ _ _).1
        · simp [f,h]
      have ht (p : Part) (a : Charges σ) : (f p a).ops ≤ a.ops + (24+2*depthOps E k) := by
        by_cases h : p.value^2≤r
        · simp only [f,h,ite_true]
          have hz := (ih (w*radix E+partDigit E p) (r-p.value^2) a.outputState).2.1
          omega
        · simp only [f,h,ite_false]; omega
      have hh (p : Part) (a : Charges σ) (ha : a.peak ≤ 20*(k+2)) :
          (f p a).peak ≤ 20*(k+2) := by
        by_cases h : p.value^2≤r
        · simp only [f,h,ite_true]; apply max_le ha
          have hz := (ih (w*radix E+partDigit E p) (r-p.value^2) a.outputState).2.2
          omega
        · simpa [f,h] using ha
      simp only [scanRow,visit,hr,ite_false]
      refine ⟨parts_map E f _ Charges.outputState hs seed,?_,?_⟩
      · have hz := parts_charge E (24+2*depthOps E k) f Charges.ops ht seed
        calc _ ≤ 6+radix E*(24+2*depthOps E k) := hz
             _ ≤ 8+radix E*(32+2*depthOps E k) :=
               Nat.add_le_add (by decide) (Nat.mul_le_mul_left _ (by omega))
             _ = 2*depthOps E (k+1) := by rw [depthOps]; ring
      · exact parts_closed E f (fun a => a.peak≤20*(k+2)) hh seed (by change 20≤_; omega)

theorem scanRoot {σ : Type} (E n : ℕ) (target : ℤ) (emit : ℕ → σ → σ) (s : σ) :
    (scanRow E emit n 0 target s).outputState = row E n target emit s ∧
      (scanRow E emit n 0 target s).ops ≤ (2*scanFactor n)*(radix E)^n ∧
      (scanRow E emit n 0 target s).peak ≤ 20*(n+1) := by
  obtain ⟨hs,ht,hh⟩ := scanRow_spec E emit n 0 target s
  refine ⟨hs, ht.trans ?_, hh⟩
  calc 2*depthOps E n ≤ 2*(scanFactor n*(radix E)^n) := Nat.mul_le_mul_left 2 (rowOps_le E n)
       _ = _ := by ring

/-- The square of an entry of absolute value at most `E` is below `2^(W-1)`, and so is the
remaining squared norm less that square when the square is at most `r`. -/
theorem residual_fits {m n E : ℕ} (G : ZMat m m) (hE : E≤maxEntry G)
    (p : Part) (hp : p.mag≤E) (r : ℤ) (hr : 0≤r) (hmax : r.natAbs≤maxEntry G) :
    (p.value^2).natAbs < 2^(Instructions.wordBits m n (gramBits G)-1) ∧
      (p.value^2≤r → (r-p.value^2).natAbs < 2^(Instructions.wordBits m n (gramBits G)-1)) :=
        by
  have hL := Instructions.limit_le_pow_width (n:=n) G hE
  have hpv : p.value.natAbs=p.mag := by cases p <;> rfl
  have hp2 : (p.value^2).natAbs ≤ E^2 := by
    rw [Int.natAbs_pow,hpv]; exact Nat.pow_le_pow_left hp _
  refine ⟨lt_of_le_of_lt (by unfold Instructions.limit; omega) hL,?_⟩
  intro h
  have hnon : 0≤r-p.value^2 := by omega
  have hsub : (r-p.value^2).natAbs≤r.natAbs := by
    have hle : r-p.value^2≤r := sub_le_self _ (sq_nonneg _)
    have he := Int.natAbs_of_nonneg hnon
    have he' := Int.natAbs_of_nonneg hr
    omega
  apply lt_of_le_of_lt _ hL
  unfold Instructions.limit; omega

end HadamardCount.Listing.Search
