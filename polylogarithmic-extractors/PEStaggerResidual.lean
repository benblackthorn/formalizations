module

public import PEImageMass
public import PEReadRepeat

public section
noncomputable section

/-! # A short read in each active block, then one direct evaluation -/

section

namespace PolylogExtractors.Readout.Stream

/-- The entropy promised to the next block. A zero promise stops the output. -/
@[expose] def key (s k j : ℕ) := if 60*s < k-j then (k-j)/2 else 0

/-- Number of bits written in the first i blocks. -/
@[expose] def got (s k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => got s k i + key s k (got s k i)/10

/-- One independent seed per block. -/
@[expose] def gather {n s : ℕ} (v k : ℕ) (E : (t : ℕ) → Word s → Word n → Word (t/10)) :
    (i : ℕ) → Word (i*s) → Word n → Word (got v k i)
  | 0 => fun _ _ => 0
  | i+1 => fun r x => extend (gather v k E i) (E (key v k (got v k i)))
      (window (i*s+s) 0 r) x

end PolylogExtractors.Readout.Stream

end

/-! ## Only logarithmically many active reads, even for large entropy -/

section

namespace PolylogExtractors.Readout.Stream

/-- A nonzero key meets the short read's threshold and leaves room for a loss of c bits. -/
theorem key_cases (s k i : ℕ) {c : ℕ} (hc : c ≤ 2*s) :
    key s k (got s k i) = 0 ∨
      30*s ≤ key s k (got s k i) ∧ got s k i + key s k (got s k i) + c ≤ k := by
  unfold key
  split <;> omega

/-- The next key never exceeds the initial entropy. -/
theorem key_le (s k i : ℕ) : key s k (got s k i) ≤ k := by
  have := key_cases s k i (le_refl (2*s))
  omega

/-- The schedule writes at most k bits. -/
theorem got_le (s k i : ℕ) : got s k i ≤ k := by
  induction i with
  | zero => simp [got]
  | succ i ih =>
    rw [got]
    have := key_cases s k i (le_refl (2*s))
    omega

/-- Each step appends bits or leaves the length unchanged. -/
theorem got_mono (s k : ℕ) : Monotone (got s k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [got]
  exact Nat.le_add_right _ _

/-- In 64 steps the remaining budget reaches the stopping range or falls by half. -/
theorem remaining_half {s : ℕ} (k i : ℕ) (hs : 1 ≤ s) :
    k - got s k (i+64) ≤ max (60*s) ((k - got s k i)/2) := by
  by_cases stop : k - got s k (i+64) ≤ 60*s
  · exact stop.trans (le_max_left _ _)
  -- Every step writes at least a twentieth of the final budget, rounded down.
  let d := (k - got s k (i+64))/20
  have gain (j : ℕ) (hj : j ≤ 64) : got s k i + j*d ≤ got s k (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := got_mono s k (show i+j ≤ i+64 by omega)
      have active : 60*s < k - got s k (i+j) := by omega
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_succ, got, key, ite_eq_left active]
      exact Nat.add_le_add (ih (by omega)) (by unfold d; omega)
  have total := gain 64 le_rfl
  unfold d at total
  omega

/-- The scheduled reads supply the full prefix requested by the long read. -/
theorem le_got_scale {s k : ℕ} (hs : 1 ≤ s) :
    k - 60*s ≤ got s k (64*readRatio s k) := by
  have bound (a : ℕ) : k - got s k (64*a) ≤ max (60*s) (k/2^a) := by
    induction a with
    | zero => simp [got]
    | succ a ih =>
      rw [Nat.mul_succ, pow_succ, ← Nat.div_div_eq_div_mul]
      have := remaining_half k (64*a) hs
      omega
  have h := bound (readRatio s k)
  have hd : k / 2^readRatio s k ≤ s := by
    have hb := Nat.div_mul_le_self k (2^readRatio s k)
    exact Nat.le_of_mul_le_mul_left (by rw [mul_comm]; exact hb.trans (le_ratio hs k))
      (pow_pos (by decide : 0 < 2) _)
  omega

theorem got_reserve {v k : ℕ} (hk : 8*v ≤ k) (i : ℕ) : got v k i + 8*v ≤ k := by
  induction i with
  | zero => simpa only [got,zero_add] using hk
  | succ i ih =>
    rw [got, key]
    split <;> omega

end PolylogExtractors.Readout.Stream

end

/-! ## Final evaluation and total seed length -/

section

namespace PolylogExtractors.Readout.Stream

open Tower

abbrev Data := JointCells.LongRequest

variable (z : Data)

@[expose] def plan := sized z.val.n (2*z.val.u) z.val.u z.val.k
  (by have := z.property.1; omega)
@[expose] def count := 64 * readRatio z.val.u z.val.k
@[expose] def spent := got z.val.u z.val.k (count z)
@[expose] def rest := z.val.k - spent z
@[expose] def width := rest z - 8*z.val.u
@[expose] def arg := rest z + 10*z.val.u
@[expose] def right := deg (level (arg z)) + deg (level (arg z))
@[expose] def finish : Word (right z) → Word z.val.n → Word (width z) :=
  leaf (level (arg z)) (width z)
theorem extra : spent z + 8*z.val.u ≤ z.val.k :=
  got_reserve z.property.2 _

theorem final_range : rest z ≤ 60*z.val.u := by
  have h := le_got_scale (k := z.val.k) z.val.hu
  unfold rest spent count
  omega

theorem exact_length : z.val.k-8*z.val.u = spent z + width z := by
  have h := extra z
  unfold width rest
  omega

end PolylogExtractors.Readout.Stream

end

/-! ## Extending a read with an independent seed -/

section

open Classical

namespace PolylogExtractors.Readout

open Finset Boxes

variable {n s j t k d c : ℕ} {μ : Word n → ℝ} {E : Word s → Word n → Word t} {ε : ℝ}

-- A class of mass at least 2⁻ᵇ retains d bits of entropy. Charge smaller classes in full.
private theorem extend_piece {b : ℕ} (hμ : Source μ k) (he : Sound E d ε)
    (hk : d + b ≤ k) (hn : 0 ≤ ε) (S : Finset (Word n))
    (T : Word s → Word t → ℝ) (hT : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) :
    (avg fun r => ∑ x ∈ S, μ x * (T r (E r x) - avg (T r))) ≤
      wt μ S * ε + 1 / (2 : ℝ)^b := by
  by_cases hS : 1 / (2 : ℝ)^b ≤ wt μ S
  · have hm : 0 < wt μ S := lt_of_lt_of_le (by positivity) hS
    have hc := is_source hμ.1 hm
    have hd : Source (Boxes.cond μ S) d := by
      refine ⟨hc.1, hc.2.1, fun x => ?_⟩
      unfold Boxes.cond
      split
      · rw [div_le_iff₀ hm]
        refine (hμ.2.2 x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hS (by positivity)))
        rw [div_mul_div_comm, one_mul, ← pow_add]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
      positivity
    have h : TV.score (fair s) (Boxes.cond μ S) (fun _ _ => 1) (fun r _ => r) E T ≤ ε :=
      (TV.bounded hT).trans (he _ hd)
    simp only [Lengths.hash_score, restrict_sum, Avg.div] at h
    rw [mul_comm (wt μ S)]
    exact ((div_le_iff₀ hm).mp h).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans (b := wt μ S) (Avg.le fun r => ?_)
    ((le_of_not_ge hS).trans (le_add_of_nonneg_left (mul_nonneg (nn hμ.1 S) hn)))
  refine sum_le_sum fun x _ => mul_le_of_le_one_right (hμ.1 x) ?_
  exact (sub_le_self _ (Avg.nonneg fun z => (hT r z).1)).trans (hT _ _).2

-- Fix the first seed and group inputs by the j-bit answer.
private theorem extend_given (hμ : Source μ k) (he : Sound E d ε)
    (hk : j + d + c ≤ k) (hn : 0 ≤ ε) (a : Word n → Word j)
    (T : Word j → Word s → Word t → ℝ) (hT : ∀ y r z, 0 ≤ T y r z ∧ T y r z ≤ 1) :
    (avg fun r => ∑ x, μ x * (T (a x) r (E r x) - avg (T (a x) r))) ≤
      ε + 1 / (2 : ℝ)^c := by
  let S (y : Word j) := univ.filter fun x => a x = y
  have mass : ∑ y, wt μ (S y) = 1 := (sum_fiberwise univ a μ).trans hμ.2.1
  rw [Avg.sum, ← sum_fiberwise univ a]
  calc
    _ ≤ ∑ y, (wt μ (S y) * ε + 1 / (2 : ℝ)^(j+c)) := by
      refine sum_le_sum fun y _ => le_trans ?_
        (extend_piece hμ he (by omega) hn (S y) (T y) (hT y))
      rw [Avg.sum]
      refine sum_le_sum fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, mass, one_mul, sum_const, card_univ, nsmul_eq_mul,
        TV.card_real, pow_add]
      field_simp

/-- Append a fresh read, retaining both seeds. Replace the new block before the old one. -/
theorem extend_sound {n p s j t k d c : ℕ} {A : Word p → Word n → Word j}
    {E : Word s → Word n → Word t} {δ ε : ℝ} (ha : Sound A k δ) (he : Sound E d ε)
    (hk : j + d + c ≤ k) (hn : 0 ≤ ε) :
    Sound (extend A E) k (δ + ε + 1 / (2 : ℝ)^c) := by
  intro μ hμ
  obtain ⟨T, hT, opt⟩ := TV.optimal (fair (p+s)) μ (fun _ _ => 1) (fun r _ => r) (extend A E)
  let U (r : Word p) (y : Word j) (v : Word s) (z : Word t) :=
    T (Fin.append r v) (Fin.append y z)
  have suffix (r : Word p) (v : Word s) : window s p (Fin.append r v) = v := by
    funext i
    exact (Window.get _ (Fin.natAdd p i)).trans (Fin.append_right _ _ i)
  have split (r : Word p) (v : Word s) (x : Word n) :
      T (Fin.append r v) (extend A E (Fin.append r v) x) - avg (T (Fin.append r v)) =
        (U r (A r x) v (E v x) - avg (U r (A r x) v)) +
        (avg (U r (A r x) v) - avg (fun y => avg (U r y v))) := by
    rw [extend, Lengths.appended, suffix, ← Grid.append_avg (T (Fin.append r v)),
      sub_add_sub_cancel]
  rw [← opt, Lengths.hash_score, ← Grid.append_avg]
  simp only [split, mul_add, sum_add_distrib, Avg.add]
  rw [add_comm, add_assoc δ]
  refine add_le_add ?_ (Avg.le fun r =>
    extend_given hμ he hk hn (A r) (U r) (fun _ _ _ => hT _ _))
  rw [Avg.interchange]
  refine Avg.le fun v => ?_
  have h : TV.score (fair p) μ (fun _ _ => 1) (fun r _ => r) A
      (fun r y => avg (U r y v)) ≤ δ :=
    (TV.bounded fun _ _ => ⟨Avg.nonneg fun _ => (hT _ _).1,
      Avg.le fun _ => (hT _ _).2⟩).trans (ha μ hμ)
  rw [Lengths.hash_score] at h
  exact h

end PolylogExtractors.Readout

end

/-! ## Soundness of repeated short reads with independent seeds -/

section

namespace PolylogExtractors.Readout.Stream

-- After the schedule stops, the extra seed remains visible but the output is unchanged.
private theorem extend_empty {n p s j k : ℕ} {A : Word p → Word n → Word j} {δ : ℝ}
    (ha : Sound A k δ) (E : Word s → Word n → Word 0) :
    Sound (extend A E) k δ := by
  have eq : extend A E = fun (r : Word (p+s)) x => A (window p 0 r) x := by
    funext r x i
    exact Fin.append_left (A (window p 0 r) x) (E (window s p r) x) i
  rw [eq]
  exact pad_sound ha (Nat.le_add_right p s)

-- Each active block costs one short-read error and one conditioning error.
theorem gather_sound {n s k c v : ℕ} (E : (t : ℕ) → Word s → Word n → Word (t/10))
    (hc : c ≤ 2*v)
    (hs : ∀ t, 30*v ≤ t → t ≤ k → Sound (E t) t (1/(2:ℝ)^c)) (i : ℕ) :
    Sound (gather v k E i) k (2*i/(2:ℝ)^c) := by
  induction i with
  | zero =>
    rw [gather, Nat.cast_zero, mul_zero, zero_div]
    exact zero_sound _ _
  | succ i ih =>
    have step : Sound (extend (gather v k E i) (E (key v k (got v k i)))) k
        (2*i/(2:ℝ)^c + 1/(2:ℝ)^c + 1/(2:ℝ)^c) := by
      rcases key_cases v k i hc with stop | ⟨low, room⟩
      · rw [stop]
        exact (extend_empty ih (E 0)).mono le_rfl
          ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      exact extend_sound ih (hs _ low (key_le v k i)) room (by positivity)
    rw [gather, show 2*((i+1:ℕ):ℝ)/(2:ℝ)^c =
        2*i/(2:ℝ)^c + 1/(2:ℝ)^c + 1/(2:ℝ)^c by push_cast; ring]
    exact pad_sound step (Nat.succ_mul i s).symm.le

theorem gather_add {n s : ℕ} (v k : ℕ) (E : (t : ℕ) → Word s → Word n → Word (t/10))
    (hE : ∀ t r x y, E t r (x+y) = E t r x + E t r y)
    (i : ℕ) (r : Word (i*s)) (x y : Word n) :
    gather v k E i r (x+y) = gather v k E i r x + gather v k E i r y := by
  induction i with
  | zero => simp only [gather,add_zero]
  | succ i ih =>
    simp only [gather,extend,ih,hE]
    exact Net.plus _ _ _ _
end PolylogExtractors.Readout.Stream

end

/-! ## Entropy and error accounts for all rounds with their full seeds -/

section

namespace PolylogExtractors.Readout.Stream

variable (z : Data)

private theorem bound (v : ℕ) (h : 20 ≤ v) : 128*v+2 ≤ 2^v := by
  induction v, h using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

theorem cost : 2 * (count z + 1) ≤ 2^z.val.u := by
  have hd := (ratio_le z.val.hu z.val.hk).trans z.property.1
  have hl := z.property.1
  have := bound z.val.u (by unfold scale at hl; omega)
  unfold count
  omega

theorem last :
    Sound (finish z) (rest z-2*z.val.u) (1/(2:ℝ)^(2*z.val.u)) := by
  have h : 8*z.val.u ≤ rest z := by
    have := extra z
    unfold rest
    omega
  apply leaf_sound_of_lengths (b := z.val.u)
  · unfold width
    omega
  · apply le_trans _ (Tower.large (arg z))
    unfold width arg
    omega
  · have hv := z.property.1
    have hl := Nat.le_pow_clog (by decide : 1 < 2) (2*z.val.n)
    unfold scale at hv
    exact le_trans (by omega : z.val.n ≤ 2^Nat.clog 2 (2*z.val.n))
      (Nat.pow_le_pow_right (by decide) (by omega))

end PolylogExtractors.Readout.Stream

end

/-! ## Independent fixed-width reads followed by one final evaluation -/

section

namespace PolylogExtractors.Stagger
open Readout Readout.Stream

/-- Each active call uses the doubled error exponent. -/
@[expose] def blockSeed (z : Data) := seed (2*z.val.u)

@[expose] def prefixSeed (z : Data) := count z * blockSeed z

@[expose] def totalSeed (z : Data) := prefixSeed z + right z

@[expose] def repeatRead (A : Kernel) (z : Data) :
    Word (prefixSeed z) → Word z.val.n → Word (spent z) :=
  gather z.val.u z.val.k (fun t => A z.val.n (2*z.val.u) (t/10)) (count z)

@[expose] def remaining (A : Kernel) (z : Data)
    (r : Word (totalSeed z)) (x : Word z.val.n) :=
  window (z.val.k-8*z.val.u) 0 (extend (repeatRead A z) (finish z) r x)

theorem totalSeed_le (z : Data) :
    totalSeed z ≤ 2^158 * z.val.u * readRatio z.val.u z.val.k := by
  let d := readRatio z.val.u z.val.k
  have hd : 1 ≤ d := by unfold d readRatio; omega
  have hv := z.val.hu
  have e : right z ≤ 1024*z.val.u := by
    have h := Tower.small (arg z)
    have hr := final_range z
    unfold right arg at *
    omega
  have u := Nat.le_mul_of_pos_right z.val.u hd
  have h : prefixSeed z = 2^157 * (z.val.u*d) := by
    change 64*d*(2^150*(2*z.val.u)) = _
    ring
  rw [totalSeed, h, Nat.mul_assoc]
  change _ ≤ 2^158 * (z.val.u * d)
  omega

theorem repeat_sound {A : Kernel} (a : Works A) (z : Data) :
    Sound (repeatRead A z) z.val.k (2*(count z:ℝ)/(2:ℝ)^(2*z.val.u)) := by
  refine gather_sound (v := z.val.u) (fun t => A z.val.n (2*z.val.u) (t/10))
    le_rfl ?_ (count z)
  intro t ht hk
  have := z.property.1
  exact a.accurate (by omega) (by omega) (hk.trans z.val.hk) trivial

theorem remaining_sound {A : Kernel} (a : Works A) (z : Data) :
    Sound (remaining A z) z.val.k (1/(2:ℝ)^z.val.u) := by
  have hk : spent z + (rest z-2*z.val.u) + 2*z.val.u ≤ z.val.k := by
    have := extra z
    unfold rest
    omega
  have h := extend_sound (repeat_sound a z) (Stream.last z) hk (by positivity)
  refine (prefix_sound h (exact_length z).le).mono le_rfl ?_
  rw [← add_div, ← add_div, two_mul z.val.u, pow_add, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), one_mul, add_assoc,
    show (1:ℝ)+1 = 2 by norm_num, show 2*(count z:ℝ)+2 = 2*((count z:ℝ)+1) by ring]
  exact_mod_cast Stream.cost z

theorem remaining_add {A : Kernel} (a : Works A) (z : Data) (r : Word (totalSeed z))
    (x y : Word z.val.n) :
    remaining A z r (x+y) = remaining A z r x + remaining A z r y := by
  have hr (b : Word (prefixSeed z)) :
      repeatRead A z b (x+y) = repeatRead A z b x + repeatRead A z b y :=
    gather_add z.val.u z.val.k (fun t => A z.val.n (2*z.val.u) (t/10))
      (fun _ => a.linear _ _ _) (count z) b x y
  have hf (b : Word (right z)) : finish z b (x+y) = finish z b x + finish z b y :=
    leaf_add (Tower.level (arg z)) (width z) b x y
  simp only [remaining, extend, hr, hf, Net.plus, Window.add]

end PolylogExtractors.Stagger

end
