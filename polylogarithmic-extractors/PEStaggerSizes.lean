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

/-- Long read parameters with `scale n ≤ u` and `8 * u ≤ k ≤ n`. -/
abbrev Data := JointCells.LongRequest

variable (z : Data)

/-- Depth at precision `2 * u` with least `d` satisfying `k ≤ 2^d * u`. -/
@[expose] def plan := sized z.val.n (2*z.val.u) z.val.u z.val.k
  (by have := z.property.1; omega)
/-- Number of separately seeded blocks, including those that emit no bits. -/
@[expose] def count := 64 * readRatio z.val.u z.val.k
/-- Total output bits of the repeated blocks before the final evaluation. -/
@[expose] def spent := got z.val.u z.val.k (count z)
/-- Entropy budget left after subtracting all repeated block outputs. -/
@[expose] def rest := z.val.k - spent z
/-- Final read length after reserving `8 * u` bits from the remaining budget. -/
@[expose] def width := rest z - 8*z.val.u
/-- Remaining entropy budget plus `10 * u`, used to choose the final field. -/
@[expose] def arg := rest z + 10*z.val.u
/-- Seed length for the final evaluation point and field multiplier. -/
@[expose] def right := deg (level (arg z)) + deg (level (arg z))
/-- Final polynomial evaluation producing the remaining output after the entropy reserve. -/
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
  have split (r : Word p) (v : Word s) (x : Word n) :
      T (Fin.append r v) (extend A E (Fin.append r v) x) - avg (T (Fin.append r v)) =
        (U r (A r x) v (E v x) - avg (U r (A r x) v)) +
        (avg (U r (A r x) v) - avg (fun y => avg (U r y v))) := by
    rw [extend, Lengths.appended, window_append_right,
      ← Grid.append_avg (T (Fin.append r v)), sub_add_sub_cancel]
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

/-- Combined length of the independent seeds for all repeated blocks. -/
@[expose] def prefixSeed (z : Data) := count z * blockSeed z

/-- Total seed length for the repeated blocks and a separately seeded final evaluation. -/
@[expose] def totalSeed (z : Data) := prefixSeed z + right z

/-- Concatenate independently seeded block reads using twice the requested error exponent. -/
@[expose] def repeatRead (A : Kernel) (z : Data) :
    Word (prefixSeed z) → Word z.val.n → Word (spent z) :=
  gather z.val.u z.val.k (fun t => A z.val.n (2*z.val.u) (t/10)) (count z)

/-- Append the separately seeded final read to obtain `k - 8 * u` output bits. -/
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

/-! # Computing the length and contents of repeated reads -/

section

namespace PolylogExtractors.Readout.Stream

variable {X : Type} {n s k i m V : X → ℕ} {v : X → ℕ → ℕ}

private theorem key_prog {j : X → ℕ} (S : Program n v s) (K : Program n v k)
    (J : Program n v j) : Program n v (fun x => key (s x) (k x) (j x)) := by
  have rest := K.sub J
  exact ((Program.const 60).mul S).chooseLT rest (rest.div (.const 2)) (.const 0)

/-- Count the bits written so far using only the previous count and the parameters. -/
theorem got_prog (S : Small n v s) (K : Small n v k) (I : Small n v i) :
    Program n v (fun x => got (s x) (k x) (i x)) := by
  let st := fun x => got (s x) (k x)
  have space : Program.Space n i st := .poly K.b fun _ _ _ => got_le _ _ _
  refine .loop st I.p I.b (.const 0) space ?_
  have prev := Program.state (v := v) space
  have t := key_prog (S.p.up i st) (K.p.up i st) prev
  exact (prev.add (t.div (.const 10))).agree fun _ => (got.eq_2 _ _ _).symm

theorem in_prefix {d b l a : ℕ} (h : b + d ≤ l) (r : Word a) :
    window d b (window l 0 r) = window d b r := by
  funext j
  rw [window, digit, dite_eq_left (show b + j.val < l by omega)]
  simp only [window, zero_add]

private theorem next_value {s m a : ℕ} (v k j : ℕ)
    (E : (t : ℕ) → Word s → Word m → Word (t/10)) (r : Word a) (x : Word m) :
    number (gather v k E (j+1) (window ((j+1)*s) 0 r) x) =
      number (gather v k E j (window (j*s) 0 r) x) +
        2^got v k j * number (E (key v k (got v k j)) (window s (j*s) r) x) := by
  rw [gather]
  dsimp only
  rw [in_prefix (by rw [zero_add, Nat.succ_mul]), extend,
    in_prefix (by omega), in_prefix le_rfl]
  exact Strip.concat _ _

/-- Evaluate each scheduled block and append it to the accumulator. -/
theorem gather_prog
    {E : (a : X) → (t : ℕ) → Word (s a) → Word (m a) → Word (t/10)}
    {r : (a : X) → Word (i a * s a)} {x : (a : X) → Word (m a)}
    (B : Small n v V) (S : Small n v s) (K : Small n v k) (I : Small n v i)
    (R : Program n v (fun a => number (r a))) (D : Program n v (fun a => number (x a)))
    (eval : ∀ (t : Steps i → ℕ) (u : (z : Steps i) → Word (s z.1)),
      Small (fun z => n z.1) (Program.indexed v i) t →
      Program (fun z => n z.1) (Program.indexed v i) (fun z => number (u z)) →
      Program (fun z => n z.1) (Program.indexed v i) (fun z => number (x z.1)) →
      Program (fun z => n z.1) (Program.indexed v i)
        (fun z => number (E z.1 (t z) (u z) (x z.1)))) :
    Program n v (fun a => number (gather (V a) (k a) (E a) (i a) (r a) (x a))) := by
  let st := fun a j => number (gather (V a) (k a) (E a) j (window (j*s a) 0 (r a)) (x a))
  have space : Program.Space n i st :=
    .width K.b fun _ _ _ => (Place.number_bound _).trans_le
      (Nat.pow_le_pow_right (by decide) (got_le _ _ _))
  have done : ∀ a, window (i a * s a) 0 (r a) = r a := by
    intro a
    funext j
    rw [window, zero_add, Window.get]
  refine Program.agree (f := fun a => st a (i a)) ?_ fun a => by simp only [st, done]
  refine .loop st I.p I.b ?_ space ?_
  · exact (Program.const 0).agree fun a => by simp [st, gather, number]
  have len : Small (fun z : Steps i => n z.1) (Program.indexed v i)
      (fun z => got (V z.1) (k z.1) z.2.val) :=
    ⟨got_prog (B.ix i) (K.ix i) I.index, (K.ix i).b.of_le fun _ => got_le _ _ _⟩
  let q := fun z : Steps i => key (V z.1) (k z.1) (got (V z.1) (k z.1) z.2.val)
  have Q : Program (fun z => n z.1) (Program.indexed v i) q :=
    key_prog (B.p.ix i) (K.p.ix i) len.p
  have T : Small (fun z => n z.1) (Program.indexed v i) q :=
    ⟨Q, (K.ix i).b.of_le fun _ => key_le _ _ _⟩
  let u := fun z : Steps i => window (s z.1) (z.2.val * s z.1) (r z.1)
  have seed := (R.ix i).extract (S.ix i) (I.index.mul (S.ix i))
  have block := eval q u T seed (D.ix i)
  exact ((Program.state space).add ((len.shift.mul block).inLoop st)).agree fun z =>
    (next_value (V z.1) (k z.1) z.2.val (E z.1) (r z.1) (x z.1)).symm

end PolylogExtractors.Readout.Stream

end

/-! ## Register programs for the long read with one independent seed per block -/

section

namespace PolylogExtractors.Readout.Stream

open Tower

variable {X : Type} {m : X → ℕ} {f : X → ℕ → ℕ} {z : X → Data}

/-- Register programs using `f` compute the input length, entropy and precision, each
polynomially bounded in `m`. -/
structure Input (m : X → ℕ) (f : X → ℕ → ℕ) (z : X → Data) : Prop where
  dim : Small m f (fun x => (z x).val.n)
  cap : Small m f (fun x => (z x).val.k)
  err : Small m f (fun x => (z x).val.u)

namespace Input

theorem supplied (z : X → Data) (v : X → ℕ → ℕ)
    (hn : ∀ x, v x 0 = (z x).val.n) (hk : ∀ x, v x 1 = (z x).val.k)
    (hu : ∀ x, v x 2 = (z x).val.u) :
    Input (fun x => (z x).val.n) v z := by
  have b := Bounded.self fun x => (z x).val.n
  refine ⟨.reg 0 hn b, .reg 1 hk (b.of_le fun x => (z x).val.hk),
    .reg 2 hu (b.of_le fun x => ?_)⟩
  have := (z x).property.2.trans (z x).val.hk
  omega

theorem cfg (h : Input m f z) : DepthProgram m f (fun x => plan (z x)) :=
  sized_prog (fun x => by have := (z x).property.1; omega) h.dim ((Small.const 2).mul h.err)
    h.err h.cap

theorem num (h : Input m f z) : Small m f (fun x => count (z x)) :=
  (Small.const 64).mul h.cfg.D

theorem used (h : Input m f z) : Small m f (fun x => spent (z x)) :=
  ⟨got_prog h.err h.cap h.num, h.cap.b.of_le fun _ => got_le _ _ _⟩

theorem tail (h : Input m f z) : Small m f (fun x => rest (z x)) :=
  h.cap.sub h.used

theorem lastQ (h : Input m f z) : Small m f (fun x => q (level (arg (z x)))) :=
  (h.tail.add ((Small.const 10).mul h.err)).qLevel

theorem rightBits (h : Input m f z) : Small m f (fun x => right (z x)) :=
  h.lastQ.degree.add h.lastQ.degree

end Input
end PolylogExtractors.Readout.Stream

end

/-! ## Program for the repeated read with independent fixed-width seeds -/

section

namespace PolylogExtractors.Stagger
open Readout Readout.Stream Tower

variable {A : Kernel} {X : Type} {m : X → ℕ} {f : X → ℕ → ℕ} {z : X → Data}

theorem blockSeed_small (h : Input m f z) : Small m f (fun x => blockSeed (z x)) :=
  seed_small ((Small.const 2).mul h.err)

theorem prefixSeed_small (h : Input m f z) : Small m f (fun x => prefixSeed (z x)) :=
  h.num.mul (blockSeed_small h)

theorem totalSeed_small (h : Input m f z) : Small m f (fun x => totalSeed (z x)) :=
  (prefixSeed_small h).add h.rightBits

theorem repeat_program {r : (x : X) → Word (prefixSeed (z x))}
    {w : (x : X) → Word (z x).val.n} (a : Runs A)
    (h : Input m f z) (hr : Program m f (fun x => number (r x)))
    (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (repeatRead A (z x) (r x) (w x))) := by
  let i := fun x => count (z x)
  exact gather_prog (E := fun x t => A (z x).val.n (2*(z x).val.u) (t/10)) (r := r) (x := w)
    h.err (blockSeed_small h) h.cap h.num hr hw fun _ u ht hu hx =>
      a (r := u) (w := fun t => w t.1) (h.dim.ix i) (((Small.const 2).mul h.err).ix i)
        (ht.div (.const 10)) hu hx

theorem remaining_program {r : (x : X) → Word (totalSeed (z x))}
    {w : (x : X) → Word (z x).val.n} (a : Runs A)
    (h : Input m f z) (hr : Program m f (fun x => number (r x)))
    (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (remaining A (z x) (r x) (w x))) := by
  let u := fun x => window (prefixSeed (z x)) 0 (r x)
  let b := fun x => window (right (z x)) (prefixSeed (z x)) (r x)
  have hu := repeat_program (r := u) (w := w) a h (hr.extract (prefixSeed_small h) (.const 0)) hw
  have hb := Program.leaf (j := fun x => level (arg (z x))) (r := b) (y := w)
    h.lastQ (h.tail.sub ((Small.const 8).mul h.err)) h.dim
    (hr.extract h.rightBits (prefixSeed_small h)) hw
  have ub := Program.concat (x := fun x => repeatRead A (z x) (u x) (w x))
    (y := fun x => finish (z x) (b x) (w x)) hu hb h.used
  exact ub.extract (h.cap.sub ((Small.const 8).mul h.err)) (.const 0)

private theorem eval_remaining (a : Runs A) :
    Program (fun x : (i : Data) × Word (totalSeed i) × Word i.val.n => x.1.val.n)
      (fun x => registers (x.1.val.args ++ [number x.2.1,number x.2.2]))
      (fun x => number (remaining A x.1 x.2.1 x.2.2)) := by
  let Y := (i : Data) × Word (totalSeed i) × Word i.val.n
  let dim := fun x : Y => x.1.val.n
  let v := fun x : Y => registers (x.1.val.args ++ [number x.2.1,number x.2.2])
  have h := Input.supplied (fun x : Y => x.1) v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hr : Program dim v (fun x => number x.2.1) :=
    Program.reg 3 (fun _ => rfl) ((totalSeed_small h).b.word fun x => x.2.1)
  have hw : Program dim v (fun x => number x.2.2) :=
    Program.reg 4 (fun _ => rfl) (h.dim.b.word fun x => x.2.2)
  exact remaining_program (r := fun x : Y => x.2.1) (w := fun x : Y => x.2.2) a h hr hw

theorem explicit_remaining (a : Works A) :
    ExplicitRead (fun i : Data => i.val) (fun i => i.val.k-8*i.val.u)
      (fun i => 2^158 * i.val.u * readRatio i.val.u i.val.k) (fun i => i.val.args) := by
  refine ⟨totalSeed, totalSeed_le, ?_, remaining A,
    fun z => ⟨remaining_add a z, remaining_sound a z⟩, eval_remaining a.runs⟩
  exact (totalSeed_small (Input.supplied (fun i : Data => i) (fun i => registers i.val.args)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))).p

end PolylogExtractors.Stagger

end

/-! ## The first length bound, including the seed and evaluation programs -/

section

namespace PolylogExtractors.Readout

/-- First read requests with `scale n ≤ u` and `max (10*j) (j+4*u) ≤ k ≤ n`. -/
abbrev FirstCase := Comparison.Request

end PolylogExtractors.Readout

end

/-! ## Both explicit read interfaces from a single long-output kernel -/

section

namespace PolylogExtractors.Stagger
open Readout

variable {A : Kernel}

private theorem inputs {X : Type} {f : X → ℕ → ℕ} (i : X → FirstCase)
    (hn : ∀ x, f x 0 = (i x).val.1.n)
    (hu : ∀ x, f x 2 = (i x).val.1.u)
    (hj : ∀ x, f x 3 = (i x).val.2) :
    let m := fun x => (i x).val.1.n
    Small m f m ∧ Small m f (fun x => (i x).val.1.u) ∧ Small m f (fun x => (i x).val.2) := by
  let m := fun x => (i x).val.1.n
  have b := Bounded.self m
  have h (x : X) := ((i x).property.2).trans (i x).val.1.hk
  exact ⟨.reg 0 hn b, .reg 2 hu (b.of_le fun x => by have := h x; dsimp [m]; omega),
    .reg 3 hj (b.of_le fun x => by have := h x; dsimp [m]; omega)⟩

private theorem eval_first (a : Runs A) :
    Program (fun x : (i : FirstCase) × Word (seed i.val.1.u) × Word i.val.1.n => x.1.val.1.n)
      (fun x => registers ((x.1.val.1.args ++ [x.1.val.2]) ++ [number x.2.1,number x.2.2]))
      (fun x => number (A x.1.val.1.n x.1.val.1.u x.1.val.2 x.2.1 x.2.2)) := by
  let X := (i : FirstCase) × Word (seed i.val.1.u) × Word i.val.1.n
  let m := fun x : X => x.1.val.1.n
  let f := fun x : X => registers ((x.1.val.1.args ++ [x.1.val.2]) ++
    [number x.2.1,number x.2.2])
  obtain ⟨n,v,j⟩ := inputs (f := f) (fun x : X => x.1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hr : Program m f (fun x => number x.2.1) :=
    Program.reg 4 (fun _ => rfl) ((seed_small v).b.word fun x => x.2.1)
  have hw : Program m f (fun x => number x.2.2) :=
    Program.reg 5 (fun _ => rfl) (n.b.word fun x => x.2.2)
  exact a (r := fun x : X => x.2.1) (w := fun x : X => x.2.2) n v j hr hw

theorem explicit_first (a : Works A) :
    ExplicitRead (fun i : FirstCase => i.val.1) (fun i => i.val.2)
      (fun i => 2^150 * i.val.1.u) (fun i => i.val.1.args ++ [i.val.2]) := by
  refine ⟨fun i => seed i.val.1.u, fun _ => le_rfl, ?_,
    fun i => A i.val.1.n i.val.1.u i.val.2, ?_, eval_first a.runs⟩
  · have h := inputs (f := fun i => registers (i.val.1.args ++ [i.val.2]))
      (fun i : FirstCase => i) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact (seed_small h.2.1).p
  · intro i
    exact ⟨a.linear _ _ _, a.accurate i.property.1 i.property.2 i.val.1.hk trivial⟩

theorem reads_of_kernel (a : Works A) : StaggeredReads :=
  ⟨2^158, by decide, explicit_first a, explicit_remaining a⟩

theorem reads_of_long (run : Runs A) (lin : Linear A)
    (acc : Accurate A (fun v j => 2^144*v < j)) : StaggeredReads :=
  reads_of_kernel (combine_works run lin acc)

end PolylogExtractors.Stagger

end

/-! ## Integer sizes for the table and its folded input -/

section

namespace PolylogExtractors.Stagger
open Tower

/-- At most one extra column. -/
@[expose] def columns (v j : ℕ) := j/(rowCount v*128)+1

/-- Coarse intervals span a power of two between half the column count
and the whole column count on the long branch. -/
@[expose] def offsetBits (v j : ℕ) := Nat.clog 2 (columns v j)-13

/-- Total bit length of the staggered table including padding for offsets. -/
@[expose] def cells (v j : ℕ) := volume (rowCount v) (offsetBits v j) (columns v j)
/-- Table min-entropy threshold allowing at most `⌊cells v j / 2^64⌋` bits of deficit. -/
@[expose] def threshold (v j : ℕ) := cells v j - cells v j / 2^64
/-- Tower level chosen for folding at scale `2^71 * v`. -/
@[expose] def fieldIndex (v : ℕ) := level (2^71*v)
/-- Binary length of a folding field element and of the projection seed. -/
@[expose] def fieldBits (v : ℕ) := deg (fieldIndex v)
/-- Step between folded row indices, reserving `16 * v` bits from the field width. -/
@[expose] def foldStride (v : ℕ) := fieldBits v - 16*v
/-- Minimum field block count whose combined width exceeds the table's bit length. -/
@[expose] def foldCount (v j : ℕ) := cells v j / fieldBits v + 1

variable {n v j k : ℕ}

/-- The arithmetic hypotheses of the long branch. -/
structure Range (n v j k : ℕ) : Prop where
  width : scale n ≤ v
  long : 2^144 * v < j
  cap : 10*j ≤ k
  dim : k ≤ n

namespace Range

variable (h : Range n v j k)
include h

theorem precision : 20 ≤ v := by have := h.width; unfold scale at this; omega
theorem vpos : 0 < v := lt_of_lt_of_le (by decide) h.precision
theorem rpos : 0 < rowCount v := Nat.mul_pos (by decide) h.vpos
theorem jpos : 0 < j := lt_of_le_of_lt (Nat.zero_le _) h.long

theorem column_width : j < columns v j * (rowCount v*128) ∧
    columns v j * (rowCount v*128) ≤ j+rowCount v*128 := by
  have hr := h.rpos
  have a := Nat.div_add_mod j (rowCount v*128)
  have b := Nat.mod_lt j (by omega : 0 < rowCount v*128)
  rw [columns, Nat.succ_mul, mul_comm (j / _)]
  omega

theorem column_cap : columns v j ≤ n := by
  have b := Nat.div_le_self j (rowCount v*128)
  unfold columns
  have := h.cap
  have := h.dim
  have := h.jpos
  omega

theorem column_many : 2^48 < columns v j := by
  by_contra! e
  have a := h.column_width.1.trans_le (Nat.mul_le_mul_right _ e)
  unfold rowCount at a
  have := h.long
  omega

end Range
end PolylogExtractors.Stagger

end
