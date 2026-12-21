module

public import PELiftScore

public section
noncomputable section

/-! # The second projection after fixing the transverse label -/

section

open Classical

namespace PolylogExtractors.Lift

variable {X Y : Type} [Fintype Y] {m t d q ℓ : ℕ}
  {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
  {Z : X → Y → ℝ} {B : Matrix X Y ℂ}

/-- After fixing the transverse coordinate, the complementary phase is a
    row sign. Project the column law to d bits and use the square estimate. -/
theorem column_projection (hq : 0 < q) (hd : 128*q ≤ d)
    (hl : ℓ^2 ≤ q*d) (hz : ∀ x y, |Z x y| ≤ 1) (hr : B.rank ≤ 2^ℓ)
    (r : Word t → X) (u : Y → Word t) (c : Word m)
    (hν : Source ν 0) (hu : ∀ z, marginalLaw ν u z ≤ 1/(2:ℝ)^(4*d))
    (hp : ∀ y, ν y ≠ 0 → ∀ z, phase (a (r z)) (b y) =
      phase (a (r z)) c * phase z (u y)) :
    ∑ y, ν y * avg (fun z => score q a b Z B (r z) y) ≤
      1/(2:ℝ)^(2*q) + (1+(2:ℝ)^(64*q))/(2:ℝ)^d := by
  obtain ⟨L,s,hL,hs,he,hpos⟩ := represent (m := d) ν u hν (D := d) (by omega)
    (by rw [show 2*d+2*d = 4*d by omega]; exact hu)
    (fun y => avg (fun z => score q a b Z B (r z) y)) _
    (fun y => abs_avg fun _ => abs_score hz _ _)
  refine he.trans (add_le_add_left ?_ _)
  exact reindex_square Z B hq hd hl hz hr a b r s (fun j => u (s j)) c L hL hs
    (fun z j => hp _ (hpos j) z)

end PolylogExtractors.Lift

end

/-! ## Slicing a label with unequal projection lengths -/

section

namespace PolylogExtractors.Lift

open Finset

/-- The transverse block has s bits and the projected block has t bits.
    No ratio between their dimensions is assumed. Conditioning above
    the mass cutoff leaves 4D bits of min-entropy on the projected block. -/
theorem surplus_slice {Y : Type} [Fintype Y] {s t D : ℕ} (ν : Y → ℝ)
    (v : Y → Word s) (u : Y → Word t) (f : Y → ℝ) (c : ℝ)
    (hν : Source ν 0)
    (hmin : ∀ i j, (∑ y, if (v y, u y) = (i, j) then ν y else 0) ≤ 1/(2:ℝ)^(s+5*D))
    (hf : ∀ y, f y ≤ 1) (hc : 0 ≤ c)
    (local_bound : ∀ (i : Word s) (ν' : Y → ℝ), Source ν' 0 →
      (∀ y, ν' y ≠ 0 → v y = i) → (∀ j, marginalLaw ν' u j ≤ 1/(2:ℝ)^(4*D)) →
      ∑ y, ν' y * f y ≤ c) :
    ∑ y, ν y * f y ≤ c + 1/(2:ℝ)^D := by
  let w (i : Word s) (y : Y) := if v y = i then ν y else 0
  let m (i : Word s) := ∑ y, w i y
  let threshold := 1/(2:ℝ)^(s+D)
  have ht : 0 < threshold := one_div_pos.mpr (pow_pos zero_lt_two _)
  have cover (y : Y) : ∑ i, w i y = ν y := by simp [w]
  have total : ∑ i, m i = 1 := by
    unfold m
    rw [sum_comm]
    simp only [cover, hν.2.1]
  have piece (i : Word s) : ∑ y, w i y * f y ≤ m i * c + threshold := by
    have hw (y : Y) : 0 ≤ w i y := ite_nonneg (hν.1 y) le_rfl
    by_cases small : m i < threshold
    · have hm : 0 ≤ m i := sum_nonneg fun y _ => hw y
      refine le_trans (b := m i) ?_ (small.le.trans (le_add_of_nonneg_left (mul_nonneg hm hc)))
      exact sum_le_sum fun y _ => mul_le_of_le_one_right (hw y) (hf y)
    have large : threshold ≤ m i := le_of_not_gt small
    have hm : 0 < m i := ht.trans_le large
    let ν' (y : Y) := w i y / m i
    have recover (y : Y) : m i * ν' y = w i y := mul_div_cancel₀ _ hm.ne'
    have source : Source ν' 0 := by
      have hn (y : Y) : 0 ≤ ν' y := div_nonneg (hw y) hm.le
      have hs : ∑ y, ν' y = 1 := by
        apply mul_left_cancel₀ hm.ne'
        rw [mul_sum, mul_one]
        exact sum_congr rfl fun y _ => recover y
      refine ⟨hn, hs, fun y => ?_⟩
      simpa only [pow_zero, div_one, hs] using
        (single_le_sum (f := ν') (fun z _ => hn z) (mem_univ y))
    have support (y : Y) (hy : ν' y ≠ 0) : v y = i := by
      by_contra h
      exact hy (by simp [ν', w, h])
    have cap (j : Word t) : marginalLaw ν' u j ≤ 1/(2:ℝ)^(4*D) := by
      apply (mul_le_mul_iff_right₀ hm).mp
      calc
        m i * marginalLaw ν' u j
            = ∑ y, if (v y, u y) = (i, j) then ν y else 0 := by
              rw [marginalLaw, mul_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [mul_ite, recover, mul_zero]
              by_cases h : u y = j <;> simp [w, h]
        _ ≤ 1/(2:ℝ)^(s+5*D) := hmin i j
        _ = threshold * (1/(2:ℝ)^(4*D)) := by
          unfold threshold
          rw [one_div_mul_one_div, ← pow_add, show s+D+4*D = s+5*D by omega]
        _ ≤ m i * (1/(2:ℝ)^(4*D)) :=
          mul_le_mul_of_nonneg_right large (one_div_pos.mpr (pow_pos zero_lt_two _)).le
    have bound := mul_le_mul_of_nonneg_left (local_bound i ν' source support cap) hm.le
    simp only [mul_sum, ← mul_assoc, recover] at bound
    exact bound.trans (le_add_of_nonneg_right ht.le)
  calc
    (∑ y, ν y * f y) = ∑ i, ∑ y, w i y * f y := by
      rw [sum_comm]
      simp only [← sum_mul, cover]
    _ ≤ ∑ i, (m i * c + threshold) := sum_le_sum fun i _ => piece i
    _ = c + 1/(2:ℝ)^D := by
      have card : (Fintype.card (Word s) : ℝ) = 2^s := by simp [Word, ZMod.card]
      rw [sum_add_distrib, ← sum_mul, total, one_mul, sum_const, card_univ, nsmul_eq_mul, card]
      unfold threshold
      rw [pow_add, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

end PolylogExtractors.Lift

end

/-! ## The two projections with unequal entropy bounds -/

section

namespace PolylogExtractors.Lift

open Classical Finset

/-- The projected and transverse label lengths can vary independently.
    The score controls the change of law even on a missing row. -/
theorem surplus_table {X Y : Type} [Fintype X] [Fintype Y] {m t d q ℓ : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {Z : X → Y → ℝ} {B : Matrix X Y ℂ}
    (hq : 2 ≤ q) (hd : 128*q ≤ d) (hl : ℓ^2 ≤ q*d)
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^(t + 2*d))
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^(m-t + 5*d))
    (hz : ∀ x y, |Z x y| ≤ 1) (hr : B.rank ≤ 2^ℓ) :
    (∑ x, μ x * ∑ y, ν y * score q a b Z B x y) ≤
      1/(2:ℝ)^(2*q) + (1+(2:ℝ)^(64*q))/(2:ℝ)^d + 1/(2:ℝ)^d +
        (1+(2:ℝ)^(64*q))/(2:ℝ)^d := by
  let M (x : X × Word m) (y : Y) := Z x.1 y
  let A : Matrix (X × Word m) Y ℂ := B.submatrix Prod.fst id
  have hM (x y) : |M x y| ≤ 1 := hz x.1 y
  have hA : A.rank ≤ 2^ℓ := (B.rank_submatrix_le Prod.fst id).trans hr
  let f := fun x : X × Word m => ∑ y, ν y * score q Prod.snd b M A x y
  obtain ⟨L,r,hL,hright,hf⟩ := surplus_first μ a hμ (by omega) ha f
    (show 0 ≤ 1+(2:ℝ)^(64*q) by positivity) (fun x => abs_expect hν fun _ => abs_score hM _ _)
  obtain ⟨E, hE⟩ := transpose_chart L hL
  let v := fun y => (E.symm (b y)).1
  let u := fun y => (E.symm (b y)).2
  have atom (i j) : (∑ y, if (v y,u y) = (i,j) then ν y else 0) ≤
      1/(2:ℝ)^(m-t + 5*d) := by
    refine le_trans (b := marginalLaw ν b (E (i,j))) ?_ (hb _)
    unfold marginalLaw
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    simp only [v, u, Prod.mk.eta, Equiv.symm_apply_eq]
    by_cases hy : b y = E (i,j) <;> simp [hy]
  refine hf.trans (add_le_add_left ?_ _)
  unfold f
  rw [Avg.sum]
  simp_rw [Avg.cmul]
  refine surplus_slice ν v u _ _ hν atom
    (fun y => Avg.le fun _ => score_le hM _ _) (by positivity) ?_
  intro i ν' hν' hv hu
  refine column_projection (a := Prod.snd) (b := b) (by omega) hd hl hM hA r u
    (E (i,0)) hν' hu ?_
  intro y hy z
  have hbu : E (i, u y) = b y := by
    rw [← hv y hy]
    exact E.apply_symm_apply (b y)
  simpa only [hbu, hright] using hE i (u y) (r z).2

end PolylogExtractors.Lift

end

/-! ## Disagreement and projection costs for high entropy labels -/

section

open Classical Finset

namespace PolylogExtractors.Lift

/-- The square takes at most a quarter of the target. Each of the five
    projection terms and the restored penalty takes at most an eighth. -/
private theorem total_cost {q d K : ℕ} (hq : 2 ≤ q) (hd : 128*q ≤ d) (hk : 68*q ≤ K) :
    1/(2:ℝ)^(2*q) + (1+(2:ℝ)^(64*q))/(2:ℝ)^d + 1/(2:ℝ)^d +
    (1+(2:ℝ)^(64*q))/(2:ℝ)^d + (2:ℝ)^(64*q)/(2:ℝ)^K ≤ 1/(2:ℝ)^q := by
  have term {i j r : ℕ} (h : i + (q+r) ≤ j) :
      (2:ℝ)^i / 2^j ≤ 1 / 2^q / 2^r := by
    rw [div_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h
  have main := term (show 0 + (q+2) ≤ 2*q by omega)
  have small := term (show 0 + (q+3) ≤ d by omega)
  have scaled := term (show 64*q + (q+3) ≤ d by omega)
  have penalty := term (show 64*q + (q+3) ≤ K by omega)
  rw [pow_zero] at main small
  have pair := add_le_add small scaled
  rw [← add_div] at pair
  have game := add_le_add (add_le_add (add_le_add main pair) small) pair
  exact (add_le_add game penalty).trans_eq (by ring)

/-- Restore the penalty using only the probability of disagreement.
    No bound on the entries of the approximating matrix is needed. -/
theorem surplus_restore {X Y : Type} [Fintype X] [Fintype Y] {m q d K : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {Z : X → Y → ℝ} {B : Matrix X Y ℂ}
    (hq : 2 ≤ q) (hd : 128*q ≤ d) (hk : 68*q ≤ K)
    (he : (∑ x, ∑ y, if B x y = (Z x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^K)
    (hg : (∑ x, μ x * ∑ y, ν y * score q a b Z B x y) ≤
      1/(2:ℝ)^(2*q) + (1+(2:ℝ)^(64*q))/(2:ℝ)^d + 1/(2:ℝ)^d +
        (1+(2:ℝ)^(64*q))/(2:ℝ)^d) :
    (∑ x, ∑ y, μ x * ν y * Z x y * phase (a x) (b y)) ≤ 1/(2:ℝ)^q := by
  have entry (x : X) (y : Y) :
      μ x * ν y * Z x y * phase (a x) (b y) =
        μ x * (ν y * score q a b Z B x y) +
          (2:ℝ)^(64*q) * (if B x y = (Z x y : ℂ) then 0 else μ x * ν y) := by
    unfold score
    split <;> ring
  have penalty := mul_le_mul_of_nonneg_left he (pow_nonneg zero_le_two (64*q))
  rw [← mul_div_assoc, mul_one] at penalty
  simp only [entry, sum_add_distrib, ← mul_sum]
  exact (add_le_add hg penalty).trans (total_cost hq hd hk)

end PolylogExtractors.Lift

end

/-! ## Recovering the two-sided correlation after projection -/

section

open Classical Finset

namespace PolylogExtractors.Lift

/-- Negating both tables preserves rank and every agreement. -/
theorem surplus_integer {X Y : Type} [Fintype X] [Fintype Y] {m t d q ℓ : ℕ}
    {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {Z : X → Y → ℝ} {B : Matrix X Y ℂ}
    (hq : 2 ≤ q) (hd : 128*q ≤ d) (hl : ℓ^2 ≤ q*d)
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^(t + 2*d))
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^(m-t + 5*d))
    (hz : ∀ x y, |Z x y| ≤ 1) (hr : B.rank ≤ 2^ℓ)
    (he : (∑ x, ∑ y, if B x y = (Z x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^(68*q)) :
    |∑ x, ∑ y, μ x * ν y * Z x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^q := by
  have upper {M : X → Y → ℝ} {A : Matrix X Y ℂ}
      (hM : ∀ x y, |M x y| ≤ 1) (hA : A.rank ≤ 2^ℓ)
      (e : (∑ x, ∑ y, if A x y = (M x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^(68*q)) :
      (∑ x, ∑ y, μ x * ν y * M x y * phase (a x) (b y)) ≤ 1/(2:ℝ)^q :=
    surplus_restore hq hd le_rfl e (surplus_table hq hd hl hμ hν ha hb hM hA)
  refine abs_le.mpr ⟨?_, upper hz hr he⟩
  have rank : (-B).rank ≤ 2^ℓ := by
    rw [← neg_one_smul ℂ B, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-1:ℂ) ≠ 0))]
    exact hr
  have neg := upper (M := fun x y => -Z x y)
    (fun x y => by rw [abs_neg]; exact hz x y) rank
    (by simpa only [Matrix.neg_apply, Complex.ofReal_neg, neg_inj] using he)
  rw [neg_le]
  simpa only [mul_neg, neg_mul, sum_neg_distrib] using neg

end PolylogExtractors.Lift

end

/-! ## Integer projection lengths from a real entropy surplus -/

section

namespace PolylogExtractors.Lift

/-- Round the requested precision and the log rank up. The first projection
    retains all but about 2d bits of the first entropy bound. The second
    bound suffices on all slices above the mass cutoff. -/
theorem surplus_round {m : ℕ} {u v D K : ℝ}
    (hK : 256 ≤ K) (hD : 1 ≤ D) (hm : (m:ℝ) + 4096 * D^2 * K ≤ u + v)
    (hu : u ≤ m) (hv : v ≤ m) :
    ∃ q d ℓ t : ℕ, 2 ≤ q ∧ 128*q ≤ d ∧ ℓ^2 ≤ q*d ∧
      K/100 ≤ q ∧ ((68*q : ℕ) : ℝ) ≤ K ∧ D*K ≤ ℓ ∧
      ((t+2*d : ℕ) : ℝ) ≤ u ∧ ((m-t+5*d : ℕ) : ℝ) ≤ v := by
  let q := ⌈K/100⌉₊
  let d := ⌊512 * D^2 * K⌋₊
  let ℓ := ⌈D*K⌉₊
  let t := ⌊u - 2 * (d:ℝ)⌋₊
  have hK' : 0 < K := by linarith only [hK]
  have hD' : 0 < D := by linarith only [hD]
  have prod : K ≤ D*K := le_mul_of_one_le_left hK'.le hD
  have prod' : K ≤ D^2*K := le_mul_of_one_le_left hK'.le (one_le_pow₀ hD)
  have qlo : K/100 ≤ q := Nat.le_ceil _
  have qhi : (q:ℝ) < K/100 + 1 := Nat.ceil_lt_add_one (by positivity)
  have dlo : 512*D^2*K < (d:ℝ) + 1 := Nat.lt_floor_add_one _
  have dhi : (d:ℝ) ≤ 512*D^2*K := Nat.floor_le (by positivity)
  have width : (ℓ:ℝ) < D*K + 1 := Nat.ceil_lt_add_one (by positivity)
  have left : 2*(d:ℝ) ≤ u := by linarith only [hm, hv, dhi, hK, prod']
  have tlo : u - 2*(d:ℝ) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have thi : (t:ℝ) ≤ u - 2*(d:ℝ) := Nat.floor_le (sub_nonneg.mpr left)
  have fit : t ≤ m := Nat.cast_le (α := ℝ) |>.mp
    (by linarith only [thi, hu, Nat.cast_nonneg (α := ℝ) d])
  refine ⟨q,d,ℓ,t,?_,?_,?_,qlo,?_,Nat.le_ceil _,?_,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ q by linarith only [qlo,hK])
  · exact_mod_cast (show 128*(q:ℝ) ≤ d by linarith only [qhi,hK,prod',dlo])
  · have h : (ℓ:ℝ)^2 ≤ (q:ℝ)*d := by
      calc
        _ ≤ (2*D*K)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by linarith only [width,prod,hK]) 2
        _ = K/100 * (400*D^2*K) := by ring
        _ ≤ _ := mul_le_mul qlo (by linarith only [hK,prod',dlo]) (by positivity)
          (Nat.cast_nonneg _)
    exact_mod_cast h
  · push_cast
    linarith only [qhi,hK]
  · push_cast
    linarith only [thi]
  · rw [Nat.cast_add, Nat.cast_sub fit]
    push_cast
    linarith only [tlo,hm,dhi,hK,prod']

end PolylogExtractors.Lift

end

/-! ## The entropy surplus estimate for general product laws -/

section

open Classical Finset

namespace PolylogExtractors.Lift

theorem label_limit {X : Type} [Fintype X] {m : ℕ} {μ : X → ℝ}
    {a : X → Word m} {u : ℝ} (hμ : Source μ 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^u) : u ≤ m := by
  have total := Compression.moved μ a (fun _ => 1)
  simp only [mul_one, hμ.2.1] at total
  have card : (Fintype.card (Word m) : ℝ) = 2^m := by simp [Word, ZMod.card]
  have cap := sum_le_sum (s := univ) fun z _ => ha z
  rw [← total, sum_const, card_univ, nsmul_eq_mul, card, mul_one_div,
    le_div_iff₀ (by positivity), one_mul, ← Real.rpow_natCast] at cap
  by_contra! h
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h).not_ge cap

/-- Only the sum of the two label min-entropies enters the dimension
    condition. The exponents and the two entropy bounds can all be real. -/
theorem surplus_general {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ} {K D u v : ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {Z : X → Y → ℝ} {B : Matrix X Y ℂ}
    (hK : 256 ≤ K) (hD : 1 ≤ D) (hm : (m:ℝ) + 4096 * D^2 * K ≤ u + v)
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^u)
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^v)
    (hz : ∀ x y, |Z x y| ≤ 1) (hr : (B.rank:ℝ) ≤ (2:ℝ)^(D*K))
    (he : (∑ x, ∑ y, if B x y = (Z x y : ℂ) then 0 else μ x * ν y) ≤ 1/(2:ℝ)^K) :
    |∑ x, ∑ y, μ x * ν y * Z x y * phase (a x) (b y)| ≤ 1/(2:ℝ)^(K/100) := by
  obtain ⟨q,d,ℓ,t,hq,hd,hl,prec,acc,width,left,right⟩ :=
    surplus_round hK hD hm (label_limit hμ ha) (label_limit hν hb)
  have weaken {w : ℝ} {j : ℕ} (h : (j:ℝ) ≤ w) : 1/(2:ℝ)^w ≤ 1/(2:ℝ)^j := by
    rw [← Real.rpow_natCast (2:ℝ) j]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le one_le_two h)
  have rank : B.rank ≤ 2^ℓ := by
    have h := hr.trans (Real.rpow_le_rpow_of_exponent_le one_le_two width)
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  refine (surplus_integer hq hd hl hμ hν (fun z => (ha z).trans (weaken left))
    (fun z => (hb z).trans (weaken right)) hz rank (he.trans (weaken acc))).trans ?_
  rw [← Real.rpow_natCast (2:ℝ) q]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le one_le_two prec)

end PolylogExtractors.Lift

end
