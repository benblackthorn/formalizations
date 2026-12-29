module

public import BHC5LiteralClock

public section

/-! The all-column identity B(F_q^[u]) = B(F_q)^val(u⁻¹),
before any trace or tensor power. Input u is a unit modulo q. -/

noncomputable section
namespace Butson.SheetMeasure.Partial

/-- Ordered pairs indexing the phase coordinates of the Fourier factor. -/
abbrev Sites (q : ℕ) := ZMod q × ZMod q

/-- Berezin matrix of the order-`q` Fourier matrix. -/
def T (q : ℕ) [NeZero q] (ξ : ℂ) : Matrix (Sites q) (Sites q) ℂ :=
  rectangle (Matrix.of (fourier ξ))

variable {q : ℕ} [NeZero q] {ξ : ℂ}

theorem clock_act (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0)
    (s : ℕ) (w : ZMod q → ZMod q → ℂ) :
    (T q ξ ^ s).mulVec (packed (synth ξ w)) =
      packed (synth ξ (shift (s : ZMod q) w)) := by
  induction s generalizing w with
  | zero =>
    have id : shift (0 : ZMod q) w = w := by
      funext a m
      simp only [shift, zero_mul, add_zero]
    rw [pow_zero, Matrix.one_mulVec, Nat.cast_zero, id]
  | succ s ih =>
    have step : (T q ξ).mulVec (packed (synth ξ w)) =
        packed (synth ξ (shift (1 : ZMod q) w)) := by
      have h := moved hz hq (1 : (ZMod q)ˣ) w
      rw [raw_one hz, inv_one] at h
      exact h
    have add : shift (s : ZMod q) (shift (1 : ZMod q) w) =
        shift ((s + 1 : ℕ) : ZMod q) w := by
      funext a m
      simp only [shift, Nat.cast_succ, add_mul, one_mul, add_assoc]
    rw [pow_succ, ← Matrix.mulVec_mulVec, step, ih, add]

private theorem packed_ext {A B : Matrix (Sites q) (Sites q) ℂ}
    (same : ∀ f : ZMod q → ZMod q → ℂ, A.mulVec (packed f) = B.mulVec (packed f)) :
    A = B := by
  apply Matrix.ext
  intro i j
  let v := fun a b : ZMod q => if (a, b) = j then (1 : ℂ) else 0
  have read (C : Matrix (Sites q) (Sites q) ℂ) : C.mulVec (packed v) i = C i j := by
    change (∑ k : Sites q, C i k * (if k = j then (1 : ℂ) else 0)) = C i j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, mul_one]
    · intro k _ ne
      rw [ite_eq_right ne, mul_zero]
  exact (read A).symm.trans ((congrFun (same v) i).trans (read B))

theorem clock_power (hz : IsPrimitiveRoot ξ q) (hq : (q : ℂ) ≠ 0) (u : (ZMod q)ˣ) :
    rectangle (raw ξ u) = T q ξ ^ (↑(u⁻¹) : ZMod q).val := by
  apply packed_ext
  intro f
  have h := moved hz hq u (analyze ξ f)
  have k := clock_act hz hq (↑(u⁻¹) : ZMod q).val (analyze ξ f)
  rw [ZMod.natCast_zmod_val] at k
  rw [synth_analyze hz hq f] at h k
  exact h.trans k.symm

end Butson.SheetMeasure.Partial
end
