module

public import ConductorDescent.Applications.MiddleRead

/-!
# A necessary solution of the augmented system

Sum the convolution over the sites of the other parity class.
Consecutive coefficients of the residual agree, which gives
the required homogeneous row with the extra coordinate one.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion DigitCheck

/-- Read the unknown entries in order, followed by one. -/
@[expose]
def unknown (M : ℕ → Bool) (k : ℕ) (Q : ResidueWord) : Word := fun j =>
  if j = 29 - k then 1 else Q (time (Solo.pos (Solo.other M) j 29))

variable {M A : ℕ → Bool} {X P Q : ResidueWord} {k r p : ℕ}

private theorem on_other (h : Input M A X P Q) (hk : Solo.count M 29 = k)
    (u : ResidueWord) (t : ℕ) :
    convolution Q u (time t) =
      ∑ j ∈ Finset.range (29 - k),
        let i := Solo.pos (Solo.other M) j 29
        u (time ((29 + t - i) % 29)) * Q (time i) := by
  rw [← hk, ← Solo.count_other, ← Solo.selected_sum _ _
    (fun i => u (time ((29 + t - i) % 29)) * Q (time i)), convolution, ← time_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Solo.other, time_sub hi']
  cases he : M i
  · exact mul_comm _ _
  rw [h.outside i hi' he, zero_mul]
  rfl

theorem Input.solve (h : Input M A X P Q) (hk : Solo.count M 29 = k)
    (hp : p < Solo.weightCard k r)
    (hx : Reads p (MiddleMasks.fixed M (Solo.weightCard k r)) X)
    (hs : Reads p (picked M k r) P) :
    Satisfies (Solo.weightCard k r) p (29 - k + 1) 28 (row M k r) (unknown M k Q) := by
  intro t ht
  have ht' : t + 1 < 29 := by omega
  have ht₀ : t < 29 := by omega
  obtain ⟨hl, hc⟩ := Reads.products hp hx hs
  have he := sub_eq_zero.mpr ((h.law (time t)).trans (h.law (time (t + 1))).symm)
  rw [residual, Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    on_other h hk, on_other h hk, ← Finset.sum_sub_distrib] at he
  rw [score, Finset.sum_range_succ]
  apply Eq.trans _ he
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [row, coeff_collect hp (Nat.lt_succ_of_lt hj'), ite_eq_right hj'.ne,
      at_diff, hl _ (Nat.mod_lt _ (by decide)), hl _ (Nat.mod_lt _ (by decide)),
      unknown, ite_eq_right hj'.ne, sub_mul]
  rw [row, coeff_collect hp (Nat.lt_succ_self _), ite_eq_left rfl, at_diff,
    hc _ ht₀, hc _ ht', unknown, ite_eq_left rfl, mul_one]

end ConductorDescent.MiddleMasks
