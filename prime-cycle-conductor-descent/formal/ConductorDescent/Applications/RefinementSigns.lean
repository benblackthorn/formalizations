module

public import ConductorDescent.Applications.RefinementMatrix
public import ConductorDescent.Applications.DigitOuter

/-!
# Assigning signs to the free columns

The numerical test checks that no off-support coordinate is
free. Thus both possibilities at each free coordinate are
covered by a binary cube.
-/

public section

namespace ConductorDescent.Refinement

open Motion

open DigitCheck

/-- All pivot rows in the stacked system. -/
@[expose]
def leading (B : Batch) : ℕ → Lanes := pivot B.width 58 86 (rows B)

/-- Mark positions with at most d free columns. -/
@[expose]
def within (B : Batch) (d : ℕ) : ℕ :=
  Plane.anyBit (tally B.width (leading B) 58) (d + 1)

/-- A free coordinate outside the support cannot be assigned a sign. -/
@[expose]
def unfilled (B : Batch) : ℕ :=
  Plane.anyBit (fun i => excluded B i &&& (DigitCheck.mask B.width ^^^
    hit B.width (leading B) i)) 58

/-- Read every assignment of signs to d free coordinates. -/
@[expose]
def signs (w : ℕ) : ℕ → ℕ → Lanes
  | 0, _ => blank
  | d + 1, j =>
    if j = d then collect (w * 2 ^ d)
      (fun i => uniform (w * 2 ^ d) (if i = 0 then 1 else -1)) 2
    else broadcast (w * 2 ^ d) 2 (signs w d j)

/-- Reconstruct each physical coordinate for every assignment. -/
@[expose]
def samples (B : Batch) (d i : ℕ) : Lanes :=
  let r := basis B.width 58 86 d (rows B) i
  total (fun j => times (broadcast B.width (2 ^ d) (get B.width j r))
    (signs B.width d j)) d

variable {B : Batch} {w p d : ℕ} {u v : ResidueWord}

theorem within_bound (hp : p < B.width) (h : within B d = DigitCheck.mask B.width) :
    free B.width p (leading B) 58 ≤ d := by
  have hh : (within B d).testBit p = true := h.symm ▸ mask_bit hp
  obtain ⟨i, hi, he⟩ := Plane.anyBit_iff.mp hh
  rw [(tally_bit hp).mp he]
  omega

theorem System.on_free (h : System (B.row p) (B.code p) u v) (hp : p < B.width)
    (he : unfilled B = 0) {j : ℕ} (hj : j < 58)
    (hf : coeff B.width p j (leading B j) = 0) :
    join u v j = 1 ∨ join u v j = -1 := by
  have h' : ¬(excluded B j).testBit p = true := by
    intro hm
    have hh : (unfilled B).testBit p = true := by
      apply Plane.anyBit_iff.mpr
      refine ⟨j, hj, ?_⟩
      have hz : (hit B.width (leading B) j).testBit p = false :=
        Bool.eq_false_iff.mpr (mt hit_bit.mp (not_not.mpr hf))
      rw [Nat.testBit_and, Nat.testBit_xor, hm, mask_bit hp, hz]
      rfl
    simp [he] at hh
  have hs := h.squares hp hj
  rw [ite_eq_right h'] at hs
  exact (by decide : ∀ z : ZMod 5, z ^ 2 = 1 → z = 1 ∨ z = -1) _ hs

theorem covers_signs (hp : p < w) (z : Word) (d : ℕ) :
    ∃ o < 2 ^ d, ∀ i < d, coeff w p o (signs w d i) = if z i = 1 then 1 else -1 := by
  induction d with
  | zero => exact ⟨0, by decide, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    obtain ⟨o, ho, he⟩ := ih
    let k : ℕ := if z d = 1 then 0 else 1
    have hk : k < 2 := by unfold k; split <;> decide
    refine ⟨k * 2 ^ d + o, ?_, fun i hi => ?_⟩
    · rw [pow_succ]
      exact field_bound ho hk
    rw [grid, signs]
    by_cases h : i = d
    · subst i
      rw [ite_eq_left rfl, coeff_collect (field_bound hp ho) hk, at_uniform (field_bound hp ho)]
      simp [k]
    rw [ite_eq_right h, coeff_broadcast (field_bound hp ho) hk, ← coeff, he _ (by omega)]

theorem samples_score {o : ℕ} (hp : p < B.width) (ho : o < 2 ^ d) (i : ℕ) :
    coeff B.width p o (samples B d i) =
      score B.width p d (basis B.width 58 86 d (rows B) i)
        (fun j => coeff B.width p o (signs B.width d j)) := by
  rw [samples, coeff, at_total, score]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, ← coeff, coeff_broadcast hp ho, at_get]
  rfl

end ConductorDescent.Refinement
