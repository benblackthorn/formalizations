/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.PrefixCount
public import HadamardCount.Listing.Meter.ListingRates

/-!
# Bounds on the number of passing prefixes

The rows of a passing prefix realize a principal submatrix of `G`.
By `exists_injective_gram_rows`, restriction to at most `n` selected row indices is
injective on the realizations of that submatrix. This gives bounds on the number of
passing prefixes at depths `d ≤ m` on inputs of any height `m`. With `n ≥ 1`,
`widths_perRow` uses the per-row cap and Theorem 3.1. With `n ≥ 2`,
`widths_traceCap` uses the trace cap and Theorem 3.3.

For `n ≥ 1`, `widths_finite` bounds the count for signs and ternary entries, since each
row of a passing prefix has squared norm at most `n`. Theorem 3.1's rate `n^2 / log(3n)`
is at most twice `perRowRate n` for `n ≥ 1`. With no columns there is at most one passing
prefix at each depth (`widths_zero`). With a negative diagonal entry there is none
(`widths_negative`).
-/

public section

namespace HadamardCount.Listing

private theorem gram_symm {m n : ℕ} (A : ZMat m n) : (rowGram A).IsSymm := by
  unfold rowGram Matrix.IsSymm; simp only [Matrix.transpose_mul,Matrix.transpose_transpose]

private theorem count_zero_rows (n : ℕ) (G : ZMat 0 0) : realizationCount 0 n G ≤ 1 :=
  (Set.ncard_le_one (Counting.realizations_finite 0 n G)).mpr (fun a _ b _ => Subsingleton.elim a b)

private theorem exp_of_logCount {a : ℕ} {T : ℝ} (h : logCount a≤T) : (a:ℝ)≤Real.exp T :=
  (le_max_right 1 (a:ℝ)).trans (by
    rw [←Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (a:ℝ)))]
    exact Real.exp_le_exp.mpr h)

/-- The number of `n`-column realizations of `G`, of any height `d`, is at most `exp T`.
Here `T ≥ 0` bounds the `logCount` of the `n`-column realizations of every symmetric
principal submatrix of `G` with between `1` and `n` rows. When realizations exist, one choice
of at most `n` row indices works for all of them. The choice can be empty. Restriction to
the chosen rows is injective on the realizations of `G`. -/
theorem charge_any_height {d n : ℕ} (G : ZMat d d) {T : ℝ} (hT : 0≤T)
    (H : ∀ (r : ℕ) (e : Fin r → Fin d), Function.Injective e → 1≤r → r≤n →
      (G.submatrix e e).IsSymm → logCount (realizationCount r n (G.submatrix e e)) ≤ T) :
    (realizationCount d n G:ℝ) ≤ Real.exp T := by
  classical
  by_cases ho : (realizations d n G).Nonempty
  · obtain ⟨r,hr,_,e,hin,hi⟩ := exists_injective_gram_rows G ho
    have hc := ncard_le_principal_realizations G e hi
    by_cases hz : r=0
    · subst r
      exact (Nat.cast_le.mpr (hc.trans (count_zero_rows _ _))).trans
        (by simpa using Real.one_le_exp hT)
    · obtain ⟨A,hA⟩ := ho
      change rowGram A = G at hA
      have hg : (G.submatrix e e).IsSymm := by rw [←hA,←rowGram_submatrix_rows]; exact gram_symm _
      exact (Nat.cast_le.mpr hc).trans (exp_of_logCount (H r e hin (by omega) hr hg))
  · have he : realizations d n G = ∅ := Set.not_nonempty_iff_eq_empty.mp ho
    simp [realizationCount,he,(Real.exp_pos T).le]

theorem principal_trace_le {m r : ℕ} (G : ZMat m m) (e : Fin r → Fin m) (hin :
    Function.Injective e)
    (hn : ∀ i, 0≤G i i) : Matrix.trace (G.submatrix e e) ≤ Matrix.trace G := by
  change (∑ i, G (e i) (e i)) ≤ ∑ j, G j j
  calc
    _ = ∑ j ∈ Finset.univ.image e, G j j := (Finset.sum_image (fun i _ j _ h => hin h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hn j)

theorem widths_perRow (hs : Counting.MultiscalePerRowBound) (K : ℝ) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n d : ℕ}, 1≤n → d≤m → ∀ (E : ℕ) (D : Alphabet)
      (G : ZMat m m),
      PerRowCap n G K → ((prefixes E n D G d).length:ℝ) ≤ Real.exp (C*perRowRate n) := by
  obtain ⟨C,hC,H⟩ := hs K hK
  refine ⟨2*C,by positivity,?_⟩
  intro m n d hn hd E D G hcap
  apply (Nat.cast_le.mpr (prefixes_length_le_realizations E n D G hd)).trans
  apply charge_any_height _ (mul_nonneg (by positivity) (perRowRate_nonneg n))
  intro r e _ hr1 hr hsym
  exact (H n r hn hr1 hr _ hsym (fun i => hcap (Fin.castLE hd (e i)))).trans
    (multiscaleRate_le_perRowRate hC.le hn)

theorem widths_traceCap (ht : Counting.SingleScaleTraceCapBound) (K : ℝ) (hK : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n d : ℕ}, 2≤n → d≤m → ∀ (E : ℕ) (D : Alphabet)
      (G : ZMat m m),
      (∀ i, 0≤G i i) → ((Matrix.trace G:ℤ):ℝ)≤K^2*(n:ℝ)^2 →
      ((prefixes E n D G d).length:ℝ) ≤ Real.exp (C*Counting.singleScaleTraceCapRate n) := by
  obtain ⟨C,hC,H⟩ := ht K hK
  refine ⟨C,hC,?_⟩
  intro m n d hn hd E D G hg hcap
  apply (Nat.cast_le.mpr (prefixes_length_le_realizations E n D G hd)).trans
  apply charge_any_height _ (mul_nonneg hC.le (traceCapRate_nonneg n))
  intro r e hin hr1 hr hsym
  let e' := (Fin.castLE hd) ∘ e
  let J := (G.submatrix (Fin.castLE hd) (Fin.castLE hd)).submatrix e e
  apply H n r hn hr1 hr J hsym
  · exact Finset.sum_nonneg (fun i _ => hg (e' i))
  · have h := principal_trace_le G e' ((Fin.castLE_injective hd).comp hin) hg
    exact (Int.cast_le.mpr h).trans hcap

theorem widths_zero (m d E : ℕ) (hd : d≤m) (D : Alphabet) (G : ZMat m m) :
    ((prefixes E 0 D G d).length:ℝ) ≤ 1 := by
  apply (Nat.cast_le.mpr (prefixes_length_le_realizations E 0 D G hd)).trans
  rw [←Real.exp_zero]
  exact charge_any_height _ le_rfl (fun r _ _ hr hh _ => by omega)

theorem widths_negative {m : ℕ} (E n d : ℕ) (D : Alphabet) (G : ZMat m m)
    (h : ¬∀ i, 0≤G i i) : (prefixes E n D G d).length=0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hq
  exact h (mem_prefixes_iff.mp hq).2.2.2.1

/-- For signs and ternary entries, with `n ≥ 1` and `d ≤ m`, the number of passing prefixes
at depth `d` is at most `exp (C * perRowRate n)`. A row of a passing prefix has entries in
`{-1, 0, 1}`, so its squared norm is at most `n`. The principal submatrix on those rows
meets the per-row cap with `K = 1`, whatever the other entries of `G` are. -/
theorem widths_finite (hs : Counting.MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ {m n d : ℕ}, 1≤n → d≤m → ∀ (E : ℕ) (D : Alphabet) (G : ZMat m m),
      (D = .sign ∨ D = .ternary) →
      ((prefixes E n D G d).length:ℝ) ≤ Real.exp (C*perRowRate n) := by
  classical
  obtain ⟨C,hC,H⟩ := hs 1 le_rfl
  refine ⟨2*C,by positivity,?_⟩
  intro m n d hn hd E D G hD
  by_cases h : (prefixes E n D G d)=[]
  · simp [h,(Real.exp_pos _).le]
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hlen,_,hv⟩ := mem_prefixes_iff.mp hp
  have diag (i : Fin d) : G (Fin.castLE hd i) (Fin.castLE hd i) ≤ n := by
    let u := Fin.castLE hd i
    have hui : u.val<p.length := hlen ▸ i.isLt
    rw [←hv.2.2.2 u u hui hui,Counting.rowGram_diag]
    have entry (j : Fin n) : (decode E m n p u j)^2 ≤ 1 := by
      have hj := hv.2.2.1 u hui j
      rcases hD with rfl|rfl
      · rcases hj with he|he <;> rw [he] <;> norm_num
      · rcases hj with he|he|he <;> rw [he] <;> norm_num
    calc (∑ j, (decode E m n p u j)^2) ≤ ∑ _j : Fin n, (1:ℤ) :=
          Finset.sum_le_sum fun j _ => entry j
      _ = n := by simp
  apply (Nat.cast_le.mpr (prefixes_length_le_realizations E n D G hd)).trans
  apply charge_any_height _ (mul_nonneg (by positivity) (perRowRate_nonneg n))
  intro r e _ h1 hr hsymmetric
  apply (H n r hn h1 hr _ hsymmetric _).trans (multiscaleRate_le_perRowRate hC.le hn)
  intro i
  change (G (Fin.castLE hd (e i)) (Fin.castLE hd (e i)) : ℝ) ≤ (1:ℝ)^2*n
  rw [one_pow,one_mul]
  exact_mod_cast diag (e i)

end HadamardCount.Listing
