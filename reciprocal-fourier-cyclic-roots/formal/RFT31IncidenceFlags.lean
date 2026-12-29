module

public import RFT31IncidenceRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {m : ℕ}

theorem probe_sub (u v b : Fin m → ℤ) : probe (u - v) b = probe u b - probe v b := by
  simp only [probe, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem probe_flag (a : Option (Fin m)) (b : Fin m → ℤ) :
    probe (flag a) b = a.elim 0 b := by
  cases a with
  | none => simp [probe, flag]
  | some i => simp [probe, flag, ite_mul]

theorem probe_arrow (a c : Option (Fin m)) (b : Fin m → ℤ) :
    probe (arrow a c) b = a.elim 0 b - c.elim 0 b := by
  rw [arrow, probe_sub, probe_flag, probe_flag]

theorem monomial_sub (y : Fin m → ℂˣ) (u v : Fin m → ℤ) :
    monomial y (u - v) = monomial y u / monomial y v := by
  simp only [monomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

theorem monomial_flag (y : Fin m → ℂˣ) (a : Option (Fin m)) :
    monomial y (flag a) = a.elim 1 y := by
  cases a with
  | none => simp [monomial, flag]
  | some i =>
    rw [monomial, Finset.prod_eq_single i]
    · simp [flag]
    · intro j _ hji
      simp [flag, Ne.symm hji]
    · simp

theorem monomial_arrow (y : Fin m → ℂˣ) (a c : Option (Fin m)) :
    monomial y (arrow a c) = a.elim 1 y / c.elim 1 y := by
  rw [arrow, monomial_sub, monomial_flag, monomial_flag]

theorem row_mixed {n : ℕ} [NeZero n] {x v : ZMod n → ℂ} {d : ℕ}
    (F : Frame n) (r : Constraint x v d) : mixed (row F r) := by
  refine ⟨slot F r.h d r.i, arrow (target F d r.j) (source F r.h d r.j),
    ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ?_⟩
  rw [row, sub_eq_add_neg]
  exact congrArg (slot F r.h d r.i + ·) (neg_sub _ _)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
