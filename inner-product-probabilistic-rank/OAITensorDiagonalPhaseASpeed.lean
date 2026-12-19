module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalPhaseALoom

import OAITensorDiagonalBound
import OAITensorDiagonalDSLArithmetic
import OAITensorDiagonalDSLLogic

/-!
# Local descriptions through mesoscopic certification

With `HasMeso`, a regular fast loom with small vertex labels and a cheap
local test gives a locally describable soup with the same value on every
input. This is a bit-level check of the costs of the separator certificate,
the peer environment, socket charges, input receipt charges, and external
tickets.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

/-- The scale budget `s.B (10^20)` for fast loom encodings and local operations. -/
abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget
local notation "cap" => s.B (10^200)

/-- Requires fast encoding and local operations, with bounds on
charge dimension and exponent and charge magnitudes. -/
structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

variable {L : Loom s} {row : Codec L.R}

local notation "receipt" => bool.prod (Soup.inputCodec s)
local notation "names" => Codec.fin s.mesoNames

private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast w cap := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy w src 0 id := .id _
  have first : row.env.Easy w src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : ((names).prod P.sep.codec).env.Easy w src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]
    exact Bound.le s
      (.add
        (.add
          (.add (.mul (.lit 5) (.add (.add (.block (10^20)) (.block (10^100))) (.lit 1))) (.lit 24))
          (.add (.add (.block (10^20)) (.block (10^100))) (.lit 1))) (.lit 1)) (.block (10^200))
      rfl)

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit w S k b) (ha : (Soup.inputCodec s).Easy w S k a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (receipt).Emits w S (k+1+(k+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : (receipt).Easy w S (k+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^(k+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast w k := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ w by exact s.B_mono (by decide)).trans
    (le_max_right ..)))).mono (
      Bound.le s (.add (.ofLe len (.block 1)) (.lit 1)) (.block (10^20)) rfl)

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := (receipt).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + k ≤ k := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : k ≤ cap := by exact s.B_mono (by decide)
  have input : rowC.Easy w rowC.src 0 id := .id _
  have self : color.env.Easy w rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy w rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := names
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]
      exact s.B_mono (by decide))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (
      Bound.le s (.mul (.add (.ofLe clog (.block (10^20))) (.lit 3)) (.lit 3)) (.block (10^200))
        rfl)
  · have r : (receipt).Fast w k :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by
        rw [Nat.card_fin]
        exact Bound.le s
          (.add (.add (.lit 1) (.add (.add (.block 1000000) (.lit 1)) (.lit 1))) (.lit 1))
          (.block (10^20)) rfl)
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (
      Bound.le s
        (.add
          (.mul (.lit 3)
            (.add (.block (10^20))
              (.add
                (.mul (.lit 3)
                  (.add (.block (10^20))
                    (.add
                      (.add
                        (.add
                          (.add (.add (.add (.block (10^20)) (.block (10^100))) (.lit 1)) (.lit 3))
                          (.lit 1))
                        (.add
                          (.add (.add (.add (.block (10^20)) (.block (10^100))) (.lit 1)) (.lit 3))
                          (.lit 1))) (.lit 1)))) (.lit 5)))) (.lit 5)) (.block (10^200)) rfl)
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits w rowC.src k (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by
          rw [← Nat.card_eq_fintype_card]
          exact h.dim.trans (s.B_mono (by decide)))
    have p (i) : (dart.prod dart).Easy w rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (
      Bound.le s
        (.add (.add (.add (.block (10^20)) (.lit 1)) (.add (.block (10^20)) (.lit 1)))
          (.add (.block (10^20)) (.mul (.lit 4) (.lit 2)))) (.block (10^200)) rfl)
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (
        Bound.le s (.add (.add (.block (10^20)) (.lit 1)) (.add (.block (10^20)) (.lit 1)))
          (.block (10^200)) rfl)

set_option linter.concreteInstances false in
theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
