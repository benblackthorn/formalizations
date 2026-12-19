module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalDSLArithmetic
public import OAITensorDiagonalHostNetwork

import OAITensorDiagonalBound
import OAITensorDiagonalDSLLogic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

/-- Label width and exponent in the bound on amount magnitude. -/
@[expose]
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

/-- A label is a bit word with `span s` positions. -/
abbrev Label := Fin (span s) → Bool
/-- Encodes a label by its `span s` Boolean coordinates. -/
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
/-- Encodes a box as a threshold bit paired with a label. -/
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
/-- Encodes a box address, one of three special addresses or a processor address. -/
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

/-- A signed amount is an integer of absolute value at most `2 ^ span s`. -/
abbrev Amt := Signed (span s)
/-- Encodes an amount with the signed integer codec at parameter `span s`. -/
abbrev amtCodec : Codec (Amt s) := signed _

/-- A letter pairs a destination address with a signed amount. -/
structure Letter where
  /-- The destination to which the letter contributes its amount. -/
  addr : Addr s
  /-- The signed amount that the letter contributes to its destination. -/
  amt : Amt s

/-- Identifies a letter with the ordered pair of its address and amount. -/
@[expose]
def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encodes a letter using the product of its address and amount codecs. -/
abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

/-- Returns the threshold bit of a box address and `false` for every other address. -/
@[expose]
def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

/-- Returns the integer bound for an address, with `true` giving 1 and `false` giving 0. -/
@[expose]
def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

/-- Returns the letter's integer amount at its destination and zero at any other address. -/
@[expose]
def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

/-- Our global condition on a collection of letter blocks. -/
@[expose]
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

/-- Returns a lexicographic key with the numeric address code before the numeric amount code. -/
@[expose]
def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom

theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]

namespace Cargo

/-- The base-two logarithm of the total number of letter positions across all processors. -/
abbrev b (s : Scale) := s.L + ch s
/-- The exponent `b s + span s` in the bound on accumulator magnitude. -/
def accBits (s : Scale) := b s + span s
/-- A signed accumulator value has absolute value at most `2 ^ accBits s`. -/
abbrev Acc (s : Scale) := Signed (accBits s)
/-- Uses the signed integer codec at parameter `accBits s` for accumulator values. -/
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

/-- A bundle pairs a letter with an accumulator value at the same position. -/
abbrev Bundle (s : Scale) := Letter s × Acc s
/-- Encodes a bundle by pairing the codecs for its letter and accumulator. -/
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Fin (2 ^ (b s))) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Fin (2 ^ (b s))) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Fin (2 ^ (b s))) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle
    (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Fin (2 ^ (b s)))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Fin (2 ^ (b s))) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Fin (2 ^ (b s)))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

/-! ## Certificate -/

/-- The Batcher network that sorts all `2 ^ b s` letters by their lexicographic keys. -/
abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
/-- The network that moves each bundle to the next global position, wrapping at the end. -/
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

/-- A processor's block of `2 ^ ch s` letters. -/
abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
/-- A block of `2 ^ ch s` accumulator values at one processor. -/
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

/-- A processor's sorting trace, accumulator block and bundle shift trace. -/
abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

/-- Encodes the sorting trace, accumulator block and shift trace as a nested product. -/
abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

/-- Pairs each letter in the final row of a local sorting trace
with the supplied accumulator at that position. -/
def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

/-- Requires both local trace predicates, the sum recurrence and the bound at each segment end. -/
def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

/-- Flattens the processor blocks and returns their letters in nondecreasing rank order. -/
def sorted := (sortNet s).output (flatten s _ x)

/-- At each sorted position, sums amounts addressed to its letter
through that position and splits by processor. -/
def totals := (flatten s _).symm (running (sorted x))

/-- At processor `p`, pairs sorted letters with the supplied accumulator block `z p`. -/
def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

/-- Builds a processor's sorting trace, running sum block and shift trace from the input cargo. -/
def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (
    Bound.le s (.add (.add (.lit 1) (.block (10^610))) (.lit 1)) (.block (10^611)) rfl)

theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact Bound.le s
      (.add
        (.mul (.lit 3)
          (.add (.block (10^611))
            (.add (.mul (.lit 3) (.add (.mul (.lit 5) (.lit 3)) (.block 1000000))) (.lit 5))))
        (.lit 5)) (.block (10^612)) rfl)

theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (
    Bound.le s (.add (.mul (.lit 7) (.block (10^610))) (.lit 37)) (.block (10^612)) rfl)

theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (
    Bound.le s (.add (.add (.block (10^612)) (.block (10^612))) (.lit 1)) (.block (10^613)) rfl)

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (
    Bound.le s
      (.add
        (.mul (.lit 7)
          (.add (.add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)) (.block (10^610))))
        (.lit 37)) (.block (10^613)) rfl)

theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (
    Bound.le s (.add (.add (.block (10^613)) (.block (10^613))) (.lit 1)) (.block (10^614)) rfl)

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      have width : Bound.Estimate s false true (b s) _ :=
        .add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)
      have sortRows : Bound.Estimate s false true
          (s.B (peak - gap / 20) * (s.B (10^613) + 1)) _ :=
        .mul (.block (peak - gap / 20)) (.add (.block (10^613)) (.lit 1))
      exact Bound.le s
        (.add
          (.add
            (.mul (.add (.ofLe (sort_depth s) (.pow width 2)) (.lit 1))
              (.add sortRows (.lit 1)))
            (.add
              (.add sortRows
                (.mul (.add (.ofLe (sh_depth s) width) (.lit 1))
                  (.add (.mul (.block (peak - gap / 20)) (.add (.block (10^614)) (.lit 1)))
                    (.lit 1)))) (.lit 1))) (.lit 1)) (.block (peak - gap / 30)) rfl)

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (
      Bound.le s
        (.add
          (.add
            (.mul (.add (.ofLe ((fast_addr s w).len_le) (.block (10^612))) (.lit 3))
              (.add (.lit 2) (.lit 3)))
            (.add
              (.add
                (.mul (.ofLe ((fast_addr s w).len_le) (.block (10^612))) (.add (.lit 2) (.lit 2)))
                (.add
                  (.mul (.add (.ofLe ((fast_amt s w).len_le) (.block (10^612))) (.lit 3))
                    (.add (.lit 2) (.lit 3))) (.lit 1))) (.lit 1))) (.lit 1)) (.block (10^615)) rfl)
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Fin (2 ^ (ch s))) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (
      Bound.le s
        (.add
          (.add (.mul (.add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)) (.lit 3))
            (.add (.mul (.ofLe ((fast_addr s w).len_le) (.block (10^612))) (.add (.lit 2) (.lit 2)))
              (.lit 1))) (.lit 1)) (.block (10^615)) rfl)
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  have accBound : Bound.Estimate s false true (accBits s) _ :=
    .add (.add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)) (.block (10^610))
  have signedBound : Bound.Estimate s false true (accBits s + 1 + 2) _ :=
    .add (.add accBound (.lit 1)) (.lit 2)
  exact (he.and (hc.imp hl)).mono (
    Bound.le s
      (.add
        (.add
          (.mul signedBound
            (.add
              (.add (.lit 1)
                (.mul signedBound
                  (.add
                    (.add (.lit 1)
                      (.add (.add (.add (.block (10^615)) (.lit 0)) (.lit 1)) (.lit 1))) (.lit 2))))
              (.lit 2)))
          (.add
            (.add (.block (10^615))
              (.add (.mul (.add accBound (.lit 3)) (.add (.add (.lit 1) (.lit 2)) (.lit 3)))
                (.lit 1))) (.lit 1))) (.lit 1)) (.block (10^620)) rfl)

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    exact Bound.le s
      (.add
        (.add
          (.add
            (.add
              (.mul (.block (peak - gap / 20))
                (.add
                  (.mul (.ofLe ((fast_letter s w).len_le) (.block (10^613)))
                    (.add (.lit 2) (.lit 2))) (.lit 1)))
              (.mul
                (.ofLe (sort_depth s)
                  (.pow (.add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)) 2))
                (.add
                  (.mul (.block (peak - gap / 20))
                    (.add
                      (.mul (.ofLe ((fast_letter s w).len_le) (.block (10^613)))
                        (.add (.add (.lit 1) (.add (.add (.lit 4) (.block (10^615))) (.lit 3)))
                          (.lit 2))) (.lit 1))) (.lit 1)))) (.lit 1))
          (.add
            (.add
              (.add
                (.add
                  (.mul (.block (peak - gap / 20))
                    (.add
                      (.mul (.ofLe ((fast_bundle s w).len_le) (.block (10^614)))
                        (.add (.lit 2) (.lit 2))) (.lit 1)))
                  (.mul
                    (.ofLe (sh_depth s)
                      (.add (.block 1000000) (.mul (.lit (peak - gap / 20)) .rounds)))
                    (.add
                      (.mul (.block (peak - gap / 20))
                        (.add
                          (.mul (.ofLe ((fast_bundle s w).len_le) (.block (10^614)))
                            (.add
                              (.add (.lit 1)
                                (.add
                                  (.add
                                    (.add
                                      (.mul
                                        (.add (.block 1000000)
                                          (.mul (.lit (peak - gap / 20)) .rounds)) (.lit 3))
                                      (.lit 1)) (.lit 1)) (.lit 1))) (.lit 2))) (.lit 1)))
                      (.lit 1)))) (.lit 1))
              (.mul (.block (peak - gap / 20)) (.add (.block (10^620)) (.lit 1)))) (.lit 1)))
        (.lit 1)) (.block (10^1020)) rfl)

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
