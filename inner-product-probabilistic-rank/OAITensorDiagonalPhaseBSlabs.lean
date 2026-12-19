module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalGrammarSpec
public import OAITensorDiagonalPhaseBProfile

import OAITensorDiagonalBound
import OAITensorDiagonalDSLGrid
import OAITensorDiagonalSoupCalculus
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-!
# Second cut of the tensor diagonal: compiling and compressing slabs

The slabs realize the job factors exactly. Given `HasCompression` and sufficiently
large `s.T`, the compressed stage approximates the starter soup's value modulo
two with error at most `1/4` at every input.

## Slab inputs
-/

/-- The type of key and packet data for a fixed length, with one packet per slot. -/
abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
/-- A guess pairs the key and packets for a length with a vector of optional rows. -/
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

/-- Encodes a guess using the codecs for its key, slot packets and optional rows. -/
abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

/-- Forms a job from the guess's key and packets at the given length index. -/
def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

/-- Returns the terminal bit function of the job specified by a guess. -/
def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

/-- Returns the product of the guessed row weights when the job
and vector satisfy `Pass`, and zero otherwise. -/
def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt

private theorem codec_fast : (A.codec n).Fast s.mesoWidth (s.B (10^1100)) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin s.mesoSize]
  exact Bound.le s
    (.add
      (.add
        (.add
          (.add (.block (10^200))
            (.mul (.ofLe (slots_card n) (.block (10^960))) (.add (.block (10^225)) (.lit 1))))
          (.lit 1))
        (.mul (.block (10^950)) (.add (.add (.mul (.lit 3) (.block (10^200))) (.lit 1)) (.lit 1))))
      (.lit 1)) (.block (10^1100)) rfl

private theorem guess_key :
    A.data.key.Easy s.mesoWidth (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst

private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy s.mesoWidth (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i

private theorem guess_row (i : Fin s.mesoSize) :
    A.data.row.option.Easy s.mesoWidth (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i

private theorem lab_easy :
    (Codec.word (Terminals n)).Easy s.mesoWidth (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2

/-! ## Canonical formatting -/

private theorem test_sorted :
    Test s.mesoWidth (A.codec n).src (s.B (10^980))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact Bound.le s
      (.add
        (.add
          (.mul (.ofLe (slots_card n) (.block (10^960)))
            (.add (.add (.mul (.add (.block (10^220)) (.lit 2)) (.lit 2)) (.lit 1)) (.lit 1)))
          (.mul (.ofLe (slots_card n) (.block (10^960)))
            (.add
              (.mul (.ofLe (slots_card n) (.block (10^960)))
                (.add
                  (.add
                    (.add (.lit 0)
                      (.mul (.add (.ofLe A.public_fast.len_le (.block (10^210))) (.lit 3))
                        (.add (.lit 0) (.lit 3)))) (.lit 1)) (.lit 1))) (.lit 1)))) (.lit 1))
      (.block (10^980)) rfl
  · simp only [z, Subtype.ext_iff]; rfl

private theorem test_ordered :
    Test s.mesoWidth (A.codec n).src (s.B (10^980)) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact Bound.le s
    (.mul (.block (10^950))
      (.add
        (.mul (.block (10^950))
          (.add
            (.add
              (.add (.lit 0)
                (.add
                  (.mul
                    (.add (.add (.lit 1) (.ofLe A.data.row_fast.len_le (.block (10^200)))) (.lit 3))
                    (.add (.lit 0) (.lit 3))) (.lit 1))) (.lit 1)) (.lit 1))) (.lit 1)))
    (.block (10^980)) rfl

private theorem test_pure :
    Test s.mesoWidth (A.codec n).src (s.B (10^980)) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact Bound.le s
      (.mul (.block (10^950))
        (.add
          (.add
            (.add (.lit 0)
              (.mul (.add (.lit 1) (.ofLe A.data.key_fast.len_le (.block (10^200))))
                (.add
                  (.add
                    (.add
                      (.mul (.add (.lit 1) (.ofLe A.data.row_fast.len_le (.block (10^200))))
                        (.lit 0)) (.add (.block (10^200)) (.lit 1))) (.lit 0)) (.lit 2)))) (.lit 1))
          (.lit 1))) (.block (10^980)) rfl
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

private theorem emissions_row :
    A.publicCodec.Emits s.mesoWidth A.data.row.src (s.B (10^260)) A.publicRow := by
  have hextra : Codec.bool.option.Emits s.mesoWidth A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (
          Bound.le s (.mul (.add (.block (10^200)) (.lit 2)) (.add (.block (10^200)) (.lit 3)))
            (.block (10^250)) rfl)
      · exact A.data.exp_easy.mono (s.B_mono (by decide))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]
        exact Bound.le s (.ofLe (A.data.exp_small r) (.exp (.block (10^200))))
          (.exp (.block (10^250))) rfl
      · rw [extra]
        exact Bound.le s (.ofLe (A.data.exp_small r) (.exp (.block (10^200))))
          (.exp (.block (10^250))) rfl
    · rw [Fintype.card_option, Fintype.card_bool]
      exact Bound.le s (.lit 3) (.block (10^250)) rfl
  exact (A.data.charge_emits.sumElim hextra).mono (
    Bound.le s (.add (.block (10^200)) (.block (10^250))) (.block (10^260)) rfl)

private theorem emissions_guessed :
    A.publicCodec.Emits s.mesoWidth (A.codec n).src (s.B (10^980))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact Bound.le s (.mul (.block (10^950)) (.add (.lit 0) (.add (.block (10^260)) (.lit 1))))
    (.block (10^980)) rfl

theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)

private theorem emissions_summary :
    A.publicCodec.Emits s.mesoWidth (A.codec n).src (s.B (10^980))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact Bound.le s (.mul (.ofLe (slots_card n) (.block (10^960))) (.block (10^220)))
    (.block (10^980)) rfl

private theorem test_pass :
    Test s.mesoWidth (A.codec n).src (s.B (10^1000))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (10^990)) (
      Bound.le s
        (.add (.block (10^980))
          (.mul (.add (.block (10^980)) (.lit 2)) (.add (.block (10^980)) (.lit 3))))
        (.block (10^990)) rfl)
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact Bound.le s
    (.add
      (.add (.block (10^980))
        (.add
          (.add (.block (10^980))
            (.add
              (.add (.block (10^980))
                (.mul (.block (10^990))
                  (.add
                    (.mul (.add (.add (.block (10^990)) (.block (10^990))) (.lit 2))
                      (.add
                        (.mul (.block (10^990))
                          (.mul (.add (.add (.block (10^990)) (.block (10^990))) (.lit 2))
                            (.add
                              (.add
                                (.mul (.ofLe A.public_fast.len_le (.block (10^210)))
                                  (.add (.add (.block (10^990)) (.block (10^990))) (.lit 2)))
                                (.block (10^990))) (.lit 3)))) (.lit 2))) (.lit 1)))) (.lit 1)))
          (.lit 1))) (.lit 1)) (.block peak) rfl

/-! ## Grid compilation -/

private theorem wt_easy :
    Digits s.mesoWidth (A.codec n).src (s.B (10^1100)) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact Bound.le s
      (.add
        (.add
          (.add (.block peak)
            (.mul (.block (10^950))
              (.mul (.lit 2) (.add (.add (.lit 0) (.add (.block (10^200)) (.lit 1))) (.lit 6)))))
          (.lit 0)) (.lit 1)) (.block (10^1100)) rfl

private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp

theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) =>
    ite_eq_right i.property),
    add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property

private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)

theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (
    Bound.le s (.add (.block 1000) (.lit 10)) (.block 10000) rfl),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact Bound.le s
    (.pow
      (.add
        (.add (.mul (.add (.ofLe n.isLt.le (.block (10^960))) (.lit 1)) (.block (10^230)))
          (.block (10^1100))) (.lit 6)) 4) (.block (10^1400)) rfl

end Starter

/-! ## The compressed stage -/

/-- A family of slabs realizing the starter's job factors, together with a grammar compression. -/
structure Stage (A : Starter s) where
  /-- The stage's family of slabs, with one slab on the terminals at each length index. -/
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  /-- The stage's grammar compression of its slab family, supplying kits and a cost gate. -/
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩

variable {A : Starter s} (E : Stage A)

/-- Returns the compressed kit at the given length index. -/
abbrev kit (n : Index s) := E.C.kit n
/-- Returns the compression's cost gate for profile temperatures and total execution costs. -/
abbrev gate := E.C.costGate

/-- Sums the terms of accepted kit executions for the profile's job bits and temperature. -/
def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

/-- Sums the bundle values of the profiles allowed at the given input. -/
@[expose]
def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-- For each profile allowed at the given input, the kits approximate, modulo two,
the product of the job factors scaled by the global temperature factor. -/
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      ((2:ℝ) ^ A.temperature p * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)

theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (
      Bound.le s (.add (.mul .processors (.block (peak - gap / 2))) (.lit 2))
        (.mul (.mul .processors (.block (peak - gap / 2))) (.block 1)) rfl)

/-! ## Exposing the grammar executions inward of bundle value -/

/-- The type of valid configurations of a job's kit exposing that job's terminal bits. -/
abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

/-- Adds the kit costs of the chosen configurations for all jobs in the profile. -/
@[expose]
def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

/-- Holds when the cost gate accepts the profile's temperature and total configuration cost. -/
@[expose]
def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

/-- Returns the gate's integer exponent for the profile temperature and total configuration cost. -/
@[expose]
def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

/-- Multiplies the configuration weights and scales the product by 2 raised to the gate exponent. -/
@[expose]
def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv

theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
