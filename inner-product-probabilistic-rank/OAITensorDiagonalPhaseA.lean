module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalDiskSpec
public import OAITensorDiagonalFinal
public import OAITensorDiagonalPhaseABus

import OAITensorDiagonalBound
import OAITensorDiagonalDSLGrid
import OAITensorDiagonalDSLLogic
import OAITensorDiagonalHostCodec
import OAITensorDiagonalPhaseALoomHost
import OAITensorDiagonalPhaseAWeave
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10

theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)

theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact Bound.le s
    (.add (.ofLe s.header_len (.add (.mul (.lit 3) (.block 1000000)) (.lit 2)))
      (.mul (.block 1000000) (.block peak))) (.block (peak + 10^10)) rfl

theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact Bound.le s
    (.logMul (.logAdd (.logPow .logProcessors (.lit 2)) (.logLit 1 0))
      (.logPow (.logPow (.exp (.block peak)) (.block 1000000)) .processors))
    (.exp (.mul .processors (.block (peak + 10^10)))) rfl

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

theorem small : (bus c).Small where
  dim := c.dim
  rows := (c.tiny _).records
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit

theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (
    Bound.le s (.mul (.mul .processors (.block (peak + 10^10))) (.block 1))
      (.mul .processors (.block (peak + 10^20))) rfl), lo, hi⟩

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, (2 : ℝ) ^ s.shift a.1 *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl

set_option linter.concreteInstances false in
theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (
      Bound.le s (.add (.mul .processors (.block (peak + 10^10))) (.lit 2))
        (.mul (.mul .processors (.block (peak + 10^10))) (.block 1)) rfl)

theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j

theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]

theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (s.B_mono (by decide))).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (
    Bound.le s
      (.pow
        (.add (.add (.ofLe (arity_bound s) (.block (peak + 10^10))) (.block (10^1200))) (.lit 6)) 4)
      (.block (10^1300)) rfl) (
    Bound.le s (.add (.block 50) (.lit 10)) (.block 100) rfl), fun u => ?_⟩
  rw [hv, finsum_eq_sum_of_fintype]
  exact ask_sum F u

end PhaseA

set_option linter.concreteInstances false in
open Classical PhaseA in
public theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
