module

public import BHP8PeakGauge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset


public section

/- Receivers for the scalar distribution of the physical powers.
   Neither compact group identification nor moment readback is a limit premise. -/
noncomputable section
namespace BHP8.Peak
open Filter
open scoped Real Topology

/-- Mean Fourier trace among clock values congruent to the chosen residue modulo four. -/
@[expose] def weight (q : ℕ) (k : Fin 4) : ℝ :=
  (4 / (q : ℝ)) * ∑ t : Fin q,
    if t.val % 4 = k.val then (q : ℝ) * Nat.gcd t.val q else 0

theorem weight_live {q : ℕ} (hq : 0 < q) : 0 < weight q 0 := by
  let i : Fin q := ⟨0,hq⟩
  let f (t : Fin q) : ℝ := if t.val % 4 = (0 : Fin 4).val then
    (q : ℝ) * Nat.gcd t.val q else 0
  have hi : 0 < f i := by
    unfold f
    rw [ite_eq_left (show i.val % 4 = (0 : Fin 4).val from rfl),
      show i.val = 0 from rfl, Nat.gcd_zero_left]
    positivity
  have hf (t : Fin q) : 0 ≤ f t := by
    unfold f
    split <;> positivity
  have s : f i ≤ ∑ t : Fin q, f t :=
    Finset.single_le_sum (fun t _ => hf t) (Finset.mem_univ i)
  exact mul_pos (by positivity : 0 < 4 / (q : ℝ)) (hi.trans_le s)

/-- Identify the two normalized dimensions with moments and separate the row and column phases. -/
structure Readback (q : ℕ) (w : Fin 4 → ℝ) (E J Ep Jp : ℕ → ℕ) : Prop where
  /-- Full real dimension per cell of the tensor power equals the cyclic trace average. -/
  real_eq (r : ℕ) : (E r : ℝ) / 36^r = realIntegral w r
  /-- Full rational dimension per cell of the tensor power equals the joint trace average. -/
  rational_eq (r : ℕ) : (J r : ℝ) / 36^r = jointIntegral w r
  /-- The full real dimension includes the common phase contribution and the dephased part. -/
  real_strip (r : ℕ) : E r = cut q r + Ep r
  /-- The full rational dimension includes the same phase contribution and its dephased part. -/
  rational_strip (r : ℕ) : J r = cut q r + Jp r

variable {q : ℕ} {E J Ep Jp : ℕ → ℕ}

theorem distribution {w : Fin 4 → ℝ} (hw : 0 < w 0)
    (h : Readback q w E J Ep Jp) :
    Leading (w 0) E J ∧ Leading (w 0) Ep Jp ∧ Share E J ∧ Share Ep Jp := by
  have l : Leading (w 0) E J := by
    constructor
    · refine (real_limit w).congr' (Eventually.of_forall ?_)
      intro r
      dsimp only
      rw [h.real_eq r]
    · refine (joint_limit w).congr' (Eventually.of_forall ?_)
      intro r
      dsimp only
      rw [h.rational_eq r]
  have j := anchored h.real_strip h.rational_strip l
  exact ⟨l,j,share hw l,share hw j⟩

theorem bare (h : Readback 1 (fun _ => 1) E J Ep Jp) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^3 * ((J r : ℝ) / 36^r))
      atTop (𝓝 (27 / (4 * π))) ∧
    Leading 1 Ep Jp ∧ Share E J ∧ Share Ep Jp := by
  have p := Real.pi_pos
  obtain ⟨⟨e,j⟩,t⟩ := distribution (w := fun _ => 1) (by norm_num) h
  change Tendsto _ atTop (𝓝 (1 * alpha / 4)) at e
  change Tendsto _ atTop (𝓝 (1 * (27 / π) / 4)) at j
  rw [show 1 * alpha / 4 = Real.sqrt 3 / (4 * Real.sqrt π) by
    unfold alpha
    field_simp] at e
  rw [show 1 * (27 / π) / 4 = 27 / (4 * π) by field_simp] at j
  exact ⟨e,j,t⟩

theorem one_external (hq : 0 < q)
    (h : Readback q (weight q) E J Ep Jp) :
    Leading (weight q 0) E J ∧ Leading (weight q 0) Ep Jp ∧ Share E J ∧ Share Ep Jp :=
  distribution (weight_live hq) h

end BHP8.Peak
end
