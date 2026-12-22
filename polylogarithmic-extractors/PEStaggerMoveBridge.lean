module

public import Mathlib.Data.Nat.Find
public import PEField
public import PESlopeGridMoves

public section
noncomputable section

/-! # Splitting the permutations by their three carries -/

section

namespace PolylogExtractors.Grid

/-- Quotient of the raw coordinate by side length `a`, reduced modulo seven. -/
@[expose] def carryDigit (a z : ℕ) : Fin 7 := ⟨z / a % 7, by omega⟩

/-- For positive `a`, the three carries count whole multiples of `a` removed from the raw grid
coordinates. -/
@[expose] def gridCarry {a : ℕ} (m : GridMove) (x : Cube a) : GridCarry :=
  let z := gridRaw a m (gridCoord x)
  (carryDigit a z.1, carryDigit a z.2.1, carryDigit a z.2.2)

/-- Put back the multiples of the side length for this part. -/
@[expose] def gridPack (a : ℕ) (y : ℕ × ℕ × ℕ) (c : GridCarry) : ℕ × ℕ × ℕ :=
  (y.1 + a*c.1.val, y.2.1 + a*c.2.1.val, y.2.2 + a*c.2.2.val)

/-- Entry at row y and column x. Only natural arithmetic on the two triples is needed. -/
@[expose] def gridEntry (a : ℕ) (l : GridLabel) (y x : ℕ × ℕ × ℕ) : Bool :=
  match l with
  | none => decide (x = y)
  | some (m, c) => decide (gridRaw a m x = gridPack a y c)

variable {a : ℕ} [NeZero a]

theorem gridCoord_injective : Function.Injective (gridCoord (a := a)) := by
  intro x y h
  simp only [gridCoord, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.val_injective a h.1)
    (Prod.ext (ZMod.val_injective a h.2.1) (ZMod.val_injective a h.2.2))

private theorem recover_coord {z : ℕ} {y : ZMod a} (hz : z < 7*a) (h : (z : ZMod a) = y) :
    z = y.val + a*(carryDigit a z).val := by
  have hq : z / a < 7 := (Nat.div_lt_iff_lt_mul (NeZero.pos a)).mpr hz
  have hm := congrArg ZMod.val h
  rw [ZMod.val_natCast] at hm
  change z = y.val + a*(z / a % 7)
  rw [← hm, Nat.mod_eq_of_lt hq, Nat.mod_add_div]

theorem gridRaw_eq_pack (m : GridMove) (x : Cube a) :
    gridRaw a m (gridCoord x) =
      gridPack a (gridCoord (movePerm a m x)) (gridCarry m x) := by
  have h := gridRaw_mod m x
  obtain ⟨h₁, h₂, h₃⟩ := gridRaw_lt m x
  exact Prod.ext (recover_coord h₁ (congrArg Prod.fst h))
    (Prod.ext (recover_coord h₂ (congrArg (fun u => u.2.1) h))
      (recover_coord h₃ (congrArg (fun u => u.2.2) h)))

private theorem unpack_coord {x y : ZMod a} {b c : Fin 7}
    (h : x.val + a*b.val = y.val + a*c.val) : x = y ∧ b = c := by
  have he := congrArg (fun n : ℕ => (n : ZMod a)) h
  simp at he
  subst y
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos a) (Nat.add_left_cancel h))⟩

theorem gridEntry_none (x y : Cube a) :
    gridEntry a none (gridCoord y) (gridCoord x) = true ↔ x = y := by
  rw [gridEntry, decide_eq_true_eq]
  exact gridCoord_injective.eq_iff

theorem gridEntry_some (m : GridMove) (c : GridCarry) (x y : Cube a) :
    gridEntry a (some (m, c)) (gridCoord y) (gridCoord x) = true ↔
      movePerm a m x = y ∧ gridCarry m x = c := by
  rw [gridEntry, decide_eq_true_eq, gridRaw_eq_pack]
  constructor
  · intro h
    simp only [gridPack, gridCoord, Prod.mk.injEq] at h
    obtain ⟨hx, hb⟩ := unpack_coord h.1
    obtain ⟨hy, hc⟩ := unpack_coord h.2.1
    obtain ⟨hz, hd⟩ := unpack_coord h.2.2
    exact ⟨Prod.ext hx (Prod.ext hy hz), Prod.ext hb (Prod.ext hc hd)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- On valid coordinates every row and every column has at most one selected entry. -/
theorem gridEntry_partial (l : GridLabel) :
    (∀ i j k : Cube a, gridEntry a l (gridCoord i) (gridCoord j) = true →
      gridEntry a l (gridCoord i) (gridCoord k) = true → j = k) ∧
    (∀ i j k : Cube a, gridEntry a l (gridCoord j) (gridCoord i) = true →
      gridEntry a l (gridCoord k) (gridCoord i) = true → j = k) := by
  suffices ∃ e : Equiv.Perm (Cube a), ∀ y x,
      gridEntry a l (gridCoord y) (gridCoord x) = true → e x = y by
    obtain ⟨e, he⟩ := this
    exact ⟨fun i j k hj hk => e.injective ((he i j hj).trans (he i k hk).symm),
      fun i j k hj hk => (he j i hj).symm.trans (he k i hk)⟩
  rcases l with _ | ⟨m, c⟩
  · exact ⟨Equiv.refl _, fun y x => (gridEntry_none x y).mp⟩
  · exact ⟨movePerm a m, fun y x h => ((gridEntry_some m c x y).mp h).1⟩

end PolylogExtractors.Grid

end

/-! ## One fixed family of patterns for all block lengths -/

section

namespace PolylogExtractors.Grid

/-- Side length of the largest cube that fits in the first block. -/
@[expose] def blockSide (w : ℕ) : ℕ :=
  Nat.findGreatest (fun a => a ^ 3 ≤ w) w

/-- The three least significant digits are the local coordinates. -/
@[expose] def blockCoord (a i : ℕ) : ℕ × ℕ × ℕ :=
  (i % a, i / a % a, i / a / a % a)

/-- A label is either the full identity or an input block, output block and grid label. -/
abbrev BlockLabel := Option (Fin 8 × Fin 8 × GridLabel)

/-- Entries outside the two indicated blocks vanish. Both indices are restricted to
    the actual dimension, so the final block needs no separate padding convention. -/
@[expose] def blockPattern (w : ℕ) : BlockLabel → Pattern w
  | none => fun i j => decide (i = j)
  | some (b, c, l) => fun i j =>
    let a := blockSide w
    if j.val / a ^ 3 = b.val ∧ i.val / a ^ 3 = c.val then
      gridEntry a l (blockCoord a i.val) (blockCoord a j.val)
    else false

theorem blockPattern_none (w : ℕ) (i j : Fin w) :
    blockPattern w none i j = decide (i = j) := rfl

/-- The first block is full, and eight blocks suffice. -/
theorem blockSide_bounds {w : ℕ} (hw : 1 ≤ w) :
    0 < blockSide w ∧ blockSide w ^ 3 ≤ w ∧ w < 8 * blockSide w ^ 3 := by
  have hpos : 1 ≤ blockSide w :=
    Nat.le_findGreatest (P := fun a => a ^ 3 ≤ w) hw (by simpa using hw)
  have hlo : blockSide w ^ 3 ≤ w :=
    Nat.findGreatest_spec (P := fun a => a ^ 3 ≤ w) hw (by simpa using hw)
  have hhi : w < (blockSide w + 1) ^ 3 := by
    by_contra! h
    have hs := (Nat.le_self_pow (by decide : 3 ≠ 0) (blockSide w + 1)).trans h
    have hn : blockSide w + 1 ≤ blockSide w :=
      Nat.le_findGreatest (P := fun a => a ^ 3 ≤ w) hs h
    omega
  refine ⟨hpos, hlo, hhi.trans_le ?_⟩
  have h := Nat.pow_le_pow_left (show blockSide w + 1 ≤ 2 * blockSide w by omega) 3
  rw [mul_pow] at h
  exact h

end PolylogExtractors.Grid

end

/-! ## Indexing the coordinates in a full cube -/

section

namespace PolylogExtractors.Grid

/-- Reduce the three local digits to an element of the cube. -/
@[expose] def blockPoint (a i : ℕ) : Cube a :=
  ((i : ZMod a), ((i / a : ℕ) : ZMod a), ((i / a / a : ℕ) : ZMod a))

/-- The position of a cube coordinate in the first block. -/
@[expose] def position {a : ℕ} (x : Cube a) : ℕ :=
  x.1.val + a * (x.2.1.val + a * x.2.2.val)

variable {a : ℕ}

theorem gridCoord_blockPoint (i : ℕ) : gridCoord (blockPoint a i) = blockCoord a i := by
  simp only [gridCoord, blockPoint, ZMod.val_natCast, blockCoord]

private theorem pair_lt [NeZero a] {k m : ℕ} (x : ZMod a) (hk : k < m) :
    x.val + a * k < a * m := by
  calc
    _ < a + a * k := Nat.add_lt_add_right x.val_lt _
    _ = a * (k + 1) := by rw [Nat.mul_succ, add_comm]
    _ ≤ _ := Nat.mul_le_mul_left a hk

theorem position_lt [NeZero a] (x : Cube a) : position x < a ^ 3 := by
  rw [show a ^ 3 = a * (a * a) by ring]
  exact pair_lt x.1 (pair_lt x.2.1 x.2.2.val_lt)

private theorem drop_digit [NeZero a] (x : ZMod a) (k : ℕ) : (x.val + a * k) / a = k := by
  rw [Nat.add_mul_div_left _ _ (NeZero.pos a), Nat.div_eq_of_lt x.val_lt, zero_add]

theorem blockPoint_position [NeZero a] (x : Cube a) : blockPoint a (position x) = x := by
  simp only [blockPoint, position, drop_digit]
  simp

/-- The three digits and the block number recover the original index. -/
theorem position_blockPoint (i : ℕ) :
    position (blockPoint a i) + a ^ 3 * (i / a ^ 3) = i := by
  have hdiv : i / a ^ 3 = i / a / a / a := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    ring
  rw [hdiv]
  simp only [position, blockPoint, ZMod.val_natCast]
  calc
    _ = i % a + a * (i / a % a + a * (i / a / a % a + a * (i / a / a / a))) := by ring
    _ = i := by rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]

end PolylogExtractors.Grid

end

/-! ## Encoding the starting point and lifting sparse offset sets -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

/-- Decode a `3 * l`-bit start into a cube of side length `2^l`. -/
@[expose] def start (l : ℕ) : Word (l*3) ≃ Cube (2^l) where
  toFun w := blockPoint (2^l) (number w)
  invFun x := Place.word (l*3) (position x)
  left_inv := by
    intro w
    have h : number w < (2^l)^3 := by rw [← pow_mul]; exact Place.number_bound w
    have e := position_blockPoint (a := 2^l) (number w)
    rw [Nat.div_eq_of_lt h, mul_zero, add_zero] at e
    exact (congrArg (Place.word (l*3)) e).trans (Place.word_number w)
  right_inv := by
    intro x
    dsimp only
    rw [Place.number_word, Nat.mod_eq_of_lt (by rw [pow_mul]; exact position_lt x)]
    exact blockPoint_position x

/-- Identify a residue modulo `a` with its representative below `a`. -/
@[expose] def projected (a : ℕ) [NeZero a] : ZMod a ≃ Fin a where
  toFun x := ⟨x.val,x.val_lt⟩
  invFun u := u.val
  left_inv := ZMod.natCast_zmod_val
  right_inv := by
    intro u
    exact Fin.ext ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt u.isLt))

/-- Cube points whose first coordinate represents an index in `U`. -/
@[expose] def liftSet {a : ℕ} [NeZero a] (U : Finset (Fin a)) :=
  univ.filter fun x : Cube a => projected a x.1 ∈ U

theorem liftSet_small {a : ℕ} [NeZero a] (U : Finset (Fin a)) (h : 2^36 * U.card ≤ a) :
    2^36 * (liftSet U).card ≤ Fintype.card (Cube a) := by
  have e : ∑ x : ZMod a, (if projected a x ∈ U then 1 else (0:ℕ)) = U.card := by
    rw [Equiv.sum_comp (projected a) (fun i => if i ∈ U then 1 else (0:ℕ))]
    simp
  have c : (liftSet U).card = U.card * (a*a) := by
    rw [liftSet, card_filter, Fintype.sum_prod_type]
    change (∑ x : ZMod a, ∑ _y : ZMod a × ZMod a,
      if projected a x ∈ U then 1 else (0:ℕ)) = _
    rw [sum_comm]
    simp only [e, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_id, mul_comm U.card]
  rw [c, ← mul_assoc]
  simpa only [Cube, Fintype.card_prod, ZMod.card] using Nat.mul_le_mul_right (a*a) h

end PolylogExtractors.Stagger.Walk

end

/-! ## Unnormalized energies -/

section

namespace PolylogExtractors.Stagger.Walk

/-- Unnormalized squared ℓ² norm of a real function. -/
@[expose] def energy {X : Type} [Fintype X] (f : X → ℝ) := ∑ x, f x ^ 2

/-- Sum of squared changes of `f` under the permutation `e`. -/
@[expose] def changeSq {X : Type} [Fintype X] (f : X → ℝ) (e : Equiv.Perm X) :=
  ∑ x, (f x - f (e x)) ^ 2

end PolylogExtractors.Stagger.Walk

end

/-! ## Variance and the squared-mean bound -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset

theorem energy_nonneg {X : Type} [Fintype X] (f : X → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem variance {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    energy (fun x => f x - avg f) =
      energy f - (Fintype.card X : ℝ) * (avg f) ^ 2 := by
  have h : (Fintype.card X : ℝ) * avg f = ∑ x, f x :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [energy, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [← h]
  ring

theorem mean_bound {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (Fintype.card X : ℝ) * (avg f)^2 ≤ energy f :=
  sub_nonneg.mp ((variance f) ▸ energy_nonneg (fun x => f x - avg f))

end PolylogExtractors.Stagger.Walk

end

/-! ## The lazy walk and its pointwise variance bound -/

section

namespace PolylogExtractors.Stagger.Walk

open Finset Grid

/-- A site of the lazy walk on the coordinate grid. See `move_agrees`. -/
abbrev Site (a : ℕ) := Grid.Cube a

/-- One of 32 choices of identity, coordinate translation or shear. -/
abbrev Coin := Option (Fin 3 ⊕ (Bool × Bool × Fin 7))

theorem coin_card : Fintype.card Coin = 32 := by
  simp only [Coin, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Cube permutation chosen by the coin, with shear parameter between −3 and 3. -/
@[expose] def move (a : ℕ) : Coin → Equiv.Perm (Site a)
  | none => Equiv.refl _
  | some (.inl j) => cubeShift a j
  | some (.inr (axis, pos, k)) => cubeShear a axis pos ((k.val : ℤ) - 3)

variable {a : ℕ} [NeZero a]

/-- Average of `f` after one uniformly chosen cube move. -/
@[expose] def transition (f : Site a → ℝ) (x : Site a) :=
  avg (fun i => f (move a i x))

theorem sum_transition (f : Site a → ℝ) : ∑ x, transition f x = ∑ x, f x := by
  simp only [transition, ← Avg.sum, Equiv.sum_comp, Avg.const]

omit [NeZero a] in
theorem transition_sub (f : Site a → ℝ) (c : ℝ) :
    transition (fun x => f x - c) = fun x => transition f x - c := by
  funext x
  rw [transition, Avg.sub, Avg.const, transition]

theorem point_gap (f : Coin → ℝ) (j : Coin) :
    (f none - f j)^2 ≤ 4*(energy f - 32*(avg f)^2) := by
  have h (i : Coin) : (f i - avg f)^2 ≤ energy f - 32*(avg f)^2 := by
    have e := variance f
    rw [coin_card, Nat.cast_ofNat] at e
    rw [← e]
    exact single_le_sum (f := fun k => (f k - avg f)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  linarith only [h none, h j, sq_nonneg (f none + f j - 2*avg f)]

end PolylogExtractors.Stagger.Walk

end

/-! ## Energy dissipation and contraction given a large move -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a : ℕ} [NeZero a]

theorem dissipation (f : Site a → ℝ) (j : Coin) :
    changeSq f (move a j) ≤ 128 * (energy f - energy (transition f)) := by
  have h := sum_le_sum (s := univ) (fun x _ => point_gap (fun d => f (move a d x)) j)
  change changeSq f (move a j) ≤
    ∑ x, 4*(energy (fun d => f (move a d x)) - 32*(transition f x)^2) at h
  have e : (∑ x, energy (fun d => f (move a d x))) = 32 * energy f := by
    rw [show (∑ x, energy (fun d => f (move a d x))) =
        ∑ d, ∑ x, f (move a d x)^2 from sum_comm]
    have u (d : Coin) : ∑ x, f (move a d x)^2 = energy f :=
      Equiv.sum_comp (move a d) (fun x => f x ^ 2)
    simp only [u, sum_const, card_univ, coin_card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← mul_sum, sum_sub_distrib, e, ← mul_sum] at h
  unfold energy at *
  linarith only [h]

theorem transition_le (f : Site a → ℝ) : energy (transition f) ≤ energy f := by
  have h : 0 ≤ changeSq f (move a none) := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, dissipation f none]

theorem contract_of_move {f : Site a → ℝ}
    (h : 0 < energy f → ∃ j : Coin, 8/10000 * energy f < changeSq f (move a j)) :
    energy (transition f) + energy f / 160000 ≤ energy f := by
  rcases (energy_nonneg f).eq_or_lt with he|he
  · linarith only [he, transition_le f]
  obtain ⟨m,hm⟩ := h he
  linarith only [dissipation f m, hm]

end PolylogExtractors.Stagger.Walk

end

section

namespace PolylogExtractors.Stagger.Walk
open Finset
open Grid

theorem move_agrees (a : ℕ) (j : GridMove) : move a (some j) = movePerm a j := by
  rcases j with i | ⟨axis,pos,k⟩ <;> rfl

end PolylogExtractors.Stagger.Walk

end
