module

public import PEDirectionPath

public section
noncomputable section

/-! # Calling the grid entry program to halve a word -/

section

namespace PolylogExtractors.Directions

variable {d : ℕ} {X : Type} {N w n b : X → ℕ} {v : X → ℕ → ℕ}

/-- Uniform computation of the grid entries from their four arguments. -/
@[expose] def Entries (P : Family d) : Prop :=
  Program (fun x : Grid.Query d => x.1)
    (fun x => registers [x.1, x.2.1.val, x.2.2.1.val, x.2.2.2.val])
    (fun x => (P x.1 x.2.1 x.2.2.1 x.2.2.2).toNat)

theorem Entries.element {P : Family d} (hp : Entries P) (sw : Small N v w)
    {a : X → Fin d} {i j : (x : X) → Fin (w x)}
    (pa : Program N v fun x => (a x).val) (pi : Program N v fun x => (i x).val)
    (pj : Program N v fun x => (j x).val) :
    Program N v (fun x => (P (w x) (a x) (i x) (j x)).toNat) := by
  refine Program.runComputed hp (fun x => ⟨w x, a x, i x, j x⟩) sw.b 4 ?_ ?_
  · intro k
    match k with
    | 0 => exact sw.p
    | 1 => exact pa
    | 2 => exact pi
    | 3 => exact pj
    | k+4 => exact .const 0
  · intro x k hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl

private theorem row_value {w : ℕ} (P : Grid.Pattern w) (y : Word w) (i : Fin w) :
    (∑ j, (P i j).toNat * (y j).val) % 2 = (Grid.act (ZMod 2) P y i).val := by
  rw [← ZMod.val_natCast, Nat.cast_sum]
  apply congrArg ZMod.val
  change _ = ∑ j, (if P i j then (1 : ZMod 2) else 0) * y j
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : P i j <;> simp

theorem Entries.row {P : Family d} (hp : Entries P) (sw : Small N v w)
    {a : X → Fin d} {i : (x : X) → Fin (w x)} {y : (x : X) → Word (w x)}
    (pa : Program N v fun x => (a x).val) (pi : Program N v fun x => (i x).val)
    (py : Program N v fun x => number (y x)) :
    Program N v (fun x => (Grid.act (ZMod 2) (P (w x) (a x)) (y x) (i x)).val) := by
  have entry := hp.element (sw.ix w) (a := fun z => a z.1) (i := fun z => i z.1)
    (j := fun z => z.2) (pa.ix w) (pi.ix w) sw.index.p
  have bit := (py.ix w).bit (i := fun z => z.2) sw.index
  have sum := Program.finSum sw
    (q := fun x j => (P (w x) (a x) (i x) j).toNat * (y x j).val) (entry.mul bit)
  exact (sum.mod (.const 2)).agree fun _ => row_value _ _ _

theorem Entries.mixed {P : Family d} (hp : Entries P) (sw : Small N v w)
    {a : X → Fin d} {u y : (x : X) → Word (w x)}
    (pa : Program N v fun x => (a x).val)
    (pu : Program N v fun x => number (u x)) (py : Program N v fun x => number (y x)) :
    Program N v (fun x => number (u x + Grid.act (ZMod 2) (P (w x) (a x)) (y x))) := by
  apply Program.bits sw
  have bit := (pu.ix w).bit (i := fun z => z.2) sw.index
  have row := hp.row (sw.ix w) (a := fun z => a z.1) (i := fun z => z.2)
    (y := fun z => y z.1) (pa.ix w) sw.index.p (py.ix w)
  exact ((bit.add row).mod (.const 2)).agree fun _ => (ZMod.val_add _ _).symm

theorem Entries.halve {P : Family d} [NeZero d] (hp : Entries P) (sw : Small N v w)
    {y : (x : X) → Word (n x)} (pb : Program N v b)
    (py : Program N v fun x => number (y x)) :
    Program N v (fun x => number (half (n x) (P (w x)) (b x) (y x))) := by
  have left := py.extract sw (.const 0)
  have right := py.extract sw sw
  have mixed := hp.mixed sw (a := fun x => slot d (b x))
    ((pb.sub (.const 2)).mod (.const d)) left right
  refine (pb.branch left (pb.chooseEQ (.const 1) right mixed)).agree fun x => ?_
  rw [half]
  split <;> first | rfl | split <;> rfl

end PolylogExtractors.Directions

end

/-! ## One loop evaluating a coded path of halvings -/

section

namespace PolylogExtractors.Directions

variable {d : ℕ} [NeZero d] {X : Type} {N m n s j z : X → ℕ} {v : X → ℕ → ℕ}

theorem small_width (hm : Small N v m) (hs : Small N v s)
    (h2 : Bounded N (fun x => 2^s x)) (hj : Small N v j) :
    Small N v (fun x => width (m x) (s x) (j x)) :=
  hm.mul ⟨(hs.sub hj).shift, h2.of_le fun _ =>
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩

theorem Entries.loop {P : Family d} (hp : Entries P)
    (hm : Small N v m) (hs : Small N v s) (h2 : Bounded N (fun x => 2^s x))
    (pz : Program N v z) {u : (x : X) → Word (n x)}
    (pu : Program N v (fun x => number (u x))) :
    Program N v (fun x => number (path P (n x) (m x) (s x) (z x) (s x) (u x))) := by
  let st := fun x j => number (path P (n x) (m x) (s x) (z x) j (u x))
  have space : Program.Space N s st := by
    refine .width (hm.b.mul h2) fun x j _ => ?_
    have hw : width (m x) (s x) j ≤ m x * 2^s x :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact (Place.number_bound _).trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine .loop st hs.p hs.b (pu.extract (small_width hm hs h2 (.const 0)) (.const 0))
    space ?_
  have nextWidth := small_width (hm.up s st) (hs.up s st) (h2.pull Sigma.fst)
    ((hs.step st).add (.const 1))
  have code := (pz.up s st).digit (.const (d+2)) (hs.step st)
  exact hp.halve nextWidth
    (n := fun a : Steps s => width (m a.1) (s a.1) a.2.val)
    (y := fun a => path P (n a.1) (m a.1) (s a.1) (z a.1) a.2.val (u a.1))
    code (Program.state space)

end PolylogExtractors.Directions

end

/-! ## The number of halvings and the size of the list -/

section

namespace PolylogExtractors.Directions

/-- Number of batches of rate doublings needed to pay for the initial
    rate and a factor three of padding. -/
@[expose] def rounds (n k : ℕ) := Nat.clog 2 (6*n / k + 1)

/-- A whole number of batches avoids a rational stopping test. -/
@[expose] def depth (d n k : ℕ) := batch d * rounds n k

/-- A common exponent for the input promise and both output bounds. -/
@[expose] def cost (d : ℕ) := 4 * ((d+2) * batch d) + 2

theorem cost_pos (d : ℕ) : 1 ≤ cost d := by unfold cost; omega

theorem enough_rounds {k : ℕ} (n : ℕ) (hk : 0 < k) :
    6*n ≤ 2^rounds n k * k := by
  rw [Nat.mul_comm _ k]
  exact (Nat.lt_mul_div_succ (6*n) hk).le.trans
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _))

private theorem rounds_cost {n k : ℕ} (hkn : k ≤ n) :
    2^rounds n k * k^4 ≤ (2*n)^4 := by
  have e : 2^rounds n k * k ≤ 16*n := by
    have a := Nat.mul_le_mul_right k
      (Small.ceiling (by decide : 1 < 2) (6*n / k + 1))
    rw [Nat.mul_right_comm, Nat.add_mul _ _ k, Nat.add_mul _ _ k, Nat.one_mul] at a
    have t := Nat.div_mul_le_self (6*n) k
    unfold rounds
    omega
  calc
    _ = (2^rounds n k * k) * k^3 := by ring
    _ ≤ 16*n * n^3 := Nat.mul_le_mul e (Nat.pow_le_pow_left hkn _)
    _ = _ := by ring

theorem list_cost {n k : ℕ} (d : ℕ) (hkn : k ≤ n) :
    4 * (d+2)^depth d n k * k^cost d ≤ (2*n)^cost d := by
  let c := (d+2) * batch d
  have e : (d+2)^depth d n k ≤ (2^rounds n k)^c := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d+2)).le _).trans ?_
    rw [← pow_mul, ← pow_mul, depth, ← Nat.mul_assoc, Nat.mul_comm (rounds n k)]
  have a := Nat.pow_le_pow_left (rounds_cost hkn) c
  rw [mul_pow, ← pow_mul k, ← pow_mul (2*n)] at a
  calc
    _ = ((d+2)^depth d n k * k^(4*c)) * (4 * k^2) := by
      rw [cost, pow_add]
      dsimp [c]
      ring
    _ ≤ (2*n)^(4*c) * (2*n)^2 := by
      refine Nat.mul_le_mul ((Nat.mul_le_mul_right _ e).trans a) ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkn _)
    _ = _ := (pow_add _ _ _).symm

variable {d : ℕ}

/-- Admissible direction instances at the exponent needed for iteration with parameter `d`. -/
abbrev Case (d : ℕ) := DirectionCase (cost d)

theorem list_fits (i : Case d) : 4 * (d+2)^depth d i.n i.k ≤ i.n :=
  Nat.le_of_mul_le_mul_right ((list_cost d i.hkn).trans i.large) (Nat.pow_pos i.hk)

theorem dyadic_fits (i : Case d) : 4 * 2^depth d i.n i.k ≤ i.n :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) _)).trans (list_fits i)

end PolylogExtractors.Directions

end

/-! ## Rounding the final width to twice an admissible degree -/

section

namespace PolylogExtractors.Directions

/-- The least width of the form 4·3^j that fits the input after s doublings. -/
@[expose] def target (n s : ℕ) := 4 * 3^Nat.clog 3 ((n-1) / (4*2^s) + 1)

theorem target_pos (n s : ℕ) : 0 < target n s :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

private theorem round_ternary {f n : ℕ} (hf : 0 < f) (hn : f ≤ n) :
    n ≤ f * 3^Nat.clog 3 ((n-1)/f + 1) ∧ f * 3^Nat.clog 3 ((n-1)/f + 1) ≤ 3*n := by
  have low := (Nat.lt_mul_div_succ (n-1) hf).trans_le
    (Nat.mul_le_mul_left f (Nat.le_pow_clog (by decide : 1 < 3) _))
  refine ⟨by omega, ?_⟩
  let t := (n-1)/f + 1
  by_cases h : 1 < t
  · have hp := Nat.pow_pred_clog_lt_self 3 h
    have e : 0 < Nat.clog 3 t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 3)).2
      (by simpa using h)
    have a : f * 3^(Nat.clog 3 t).pred ≤ n-1 :=
      (Nat.mul_le_mul_left f (Nat.le_of_lt_succ hp)).trans (Nat.mul_div_le _ _)
    change f * 3^Nat.clog 3 t ≤ 3*n
    rw [← Nat.succ_pred_eq_of_pos e, pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3]
    omega
  rw [Nat.clog_of_right_le_one (le_of_not_gt h), pow_zero, Nat.mul_one]
  omega

theorem padding {s n : ℕ} (hf : 4 * 2^s ≤ n) :
    n ≤ width (target n s) s 0 ∧ width (target n s) s 0 ≤ 3*n := by
  rw [width, Nat.sub_zero, target, Nat.mul_right_comm]
  exact round_ternary (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hf

variable {d : ℕ}

/-- Final projection width after all rounds, rounded to the form `4 * 3^j`. -/
@[expose] def len (i : Case d) := width (target i.n (depth d i.n i.k))
    (depth d i.n i.k) (depth d i.n i.k)

/-- Number of projection paths with `d+2` choices per level. -/
@[expose] def count (i : Case d) := (d+2)^depth d i.n i.k

theorem direction_sizes (i : Case d) :
    (∃ j : ℕ, len i = 4 * 3^j) ∧
    i.n * i.k^cost d ≤ len i * (2*i.n)^cost d ∧
    1 ≤ count i ∧ count i * i.k^cost d ≤ (2*i.n)^cost d := by
  have h : count i * i.k^cost d ≤ (2*i.n)^cost d :=
    (Nat.mul_le_mul_right _ (show count i ≤ 4 * count i by omega)).trans
      (list_cost d i.hkn)
  refine ⟨?_, ?_, Nat.pow_pos (by omega : 0 < d+2), h⟩
  · rw [len, width_end]
    exact ⟨_,rfl⟩
  have a := (padding (dyadic_fits i)).1
  rw [width, Nat.sub_zero] at a
  have b : i.n ≤ len i * count i := by
    rw [len, width_end]
    exact a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) _))
  exact (Nat.mul_le_mul_right _ b).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h)

end PolylogExtractors.Directions

end

/-! ## The numerical parameters in a uniform program -/

section

namespace PolylogExtractors.Directions

variable {d : ℕ} {X : Type} {N n k s : X → ℕ} {v : X → ℕ → ℕ}

theorem small_depth (d : ℕ) (sn : Small N v n) (sk : Small N v k) :
    Small N v (fun x => depth d (n x) (k x)) :=
  (Small.const (batch d)).mul
    (((((Small.const 6).mul sn).div sk).add (.const 1)).clog (by decide))

theorem small_target (sn : Small N v n) (ss : Small N v s) (h2 : Bounded N (fun x => 2^s x)) :
    Small N v (fun x => target (n x) (s x)) :=
  (Small.const 4).mul
    ((((sn.sub (.const 1)).div ((Small.const 4).mul ⟨ss.shift, h2⟩)).add
      (.const 1)).roundUp (by decide))

theorem bounded_width_factor (i : X → Case d) (b : Bounded N (fun x => (i x).n)) :
    Bounded N (fun x => 2^depth d (i x).n (i x).k) :=
  b.of_le fun x => (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (dyadic_fits (d := d) (i x))

end PolylogExtractors.Directions

end

/-! ## Reading the parameters and bounding the path code -/

section

namespace PolylogExtractors.Directions

variable {d : ℕ}

/-- Registers holding the ambient dimension and source entropy for constructing directions. -/
abbrev args (i : Case d) := registers [i.n, i.k]

theorem sizes_program (d : ℕ) :
    Program (fun i : Case d => i.n) (args (d := d)) (len (d := d)) ∧
    Program (fun i : Case d => i.n) (args (d := d)) (count (d := d)) := by
  let n := fun i : Case d => i.n
  have sn : Small n (args (d := d)) n := ⟨.load (.const 0) (Bounded.self n).fits, .self n⟩
  have bk : Bounded n (fun i : Case d => i.k) := (Bounded.self n).of_le fun i => i.hkn
  have sk : Small n (args (d := d)) (fun i : Case d => i.k) := ⟨.load (.const 1) bk.fits, bk⟩
  have ss := small_depth d sn sk
  have h2 := bounded_width_factor (d := d) (fun i : Case d => i) sn.b
  have sm := small_target sn ss h2
  exact ⟨(small_width sm ss h2 ss).p, (Program.const (d+2)).exp ss⟩

/-- Admissible instance, projection path index and word for one evaluation. -/
abbrev Query (d : ℕ) := (i : Case d) × Fin (count (d := d) i) × Word i.n

theorem query_code_bound (d : ℕ) :
    Bounded (fun z : Query d => z.1.n) (fun z => z.2.1.val) := by
  refine (Bounded.self _).of_le fun z => z.2.1.isLt.le.trans ?_
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (list_fits (d := d) z.1)

end PolylogExtractors.Directions

end

/-! ## Iterating the rate improvement until the target is reached -/

section

open Module

namespace PolylogExtractors.Directions

private theorem next_rate {R a r q w j : ℕ} (hR : 0 < R)
    (old : 9 * (2 * w) ≤ 10 * r ∨ (R+1)^j * a ≤ (2 * R)^j * r)
    (step : 9 * w ≤ 10 * q ∨ (R+1) * r ≤ 2 * R * q) :
    9 * w ≤ 10 * q ∨ (R+1)^(j+1) * a ≤ (2 * R)^(j+1) * q := by
  rcases step with h | h
  · exact Or.inl h
  rcases old with last | last
  · have hq : r ≤ 2 * q := by
      apply Nat.le_of_mul_le_mul_left _ hR
      rw [← Nat.mul_assoc, Nat.mul_comm R 2]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h
    exact Or.inl (by omega)
  right
  calc
    _ = (R+1) * ((R+1)^j * a) := by rw [pow_succ', Nat.mul_assoc]
    _ ≤ (R+1) * ((2 * R)^j * r) := Nat.mul_le_mul_left _ last
    _ = (2 * R)^j * ((R+1) * r) := Nat.mul_left_comm _ _ _
    _ ≤ (2 * R)^j * (2 * R * q) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ, Nat.mul_assoc ((2 * R)^j)]

variable {n d m s : ℕ} [NeZero d]

/-- Simultaneous expansion at every positive width. -/
@[expose] def Expanding (P : Family d) : Prop :=
  ∀ w : ℕ, 0 < w → Expands (fun i => Grid.act (ZMod 2) (P w i)) w

/-- A path prefix achieves the target rate or the full multiplicative gain. -/
theorem good_path (P : Family d) (expand : Expanding P)
    (hm : 0 < m) (hpad : n ≤ width m s 0) (U : Submodule (ZMod 2) (Word n))
    (j : ℕ) (hj : j ≤ s) :
    ∃ z : ℕ, z < (d+2)^j ∧
      (9 * width m s j ≤ 10 * finrank (ZMod 2) (U.map (path P n m s z j)) ∨
        (batch d + 1)^j * finrank (ZMod 2) U ≤
          (2 * batch d)^j * finrank (ZMod 2) (U.map (path P n m s z j))) := by
  induction j with
  | zero =>
    refine ⟨0, by simp, Or.inr ?_⟩
    rw [pad_rank P hpad, pow_zero, pow_zero]
  | succ j ih =>
    obtain ⟨z, hz, old⟩ := ih (by omega)
    have hw := width_next m (show j < s by omega)
    obtain ⟨b, step⟩ := good_half _ (expand _ (width_pos hm s (j+1))) hw.le
      (U.map (path P n m s z j))
    refine ⟨_, code_bound hz b, ?_⟩
    rw [path_extend P n m s hz b, Submodule.map_comp]
    exact next_rate (batch_pos d) (old.imp_left fun e => hw ▸ e) step

end PolylogExtractors.Directions

end
