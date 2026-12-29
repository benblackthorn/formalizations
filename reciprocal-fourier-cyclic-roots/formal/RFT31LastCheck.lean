module

public import RFT31LastCast

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

theorem every_at {f : ℕ → Bool} {n j : ℕ} (h : every f n = true) (hj : j < n) :
    f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    by_cases he : j = n
    · rw [he]; exact hb
    · exact ih ha (by omega)

theorem scan_at {f : ℕ → Bool} (h : scan f = true) {n : ℕ} (hn : n < conductor) :
    f n = true := by
  unfold conductor at hn
  unfold scan at h
  have h1 := every_at h (show n/26 < 30 by omega)
  have h2 := every_at h1 (show n%26 < 26 by omega)
  change f (26*(n/26)+n%26) = true at h2
  rwa [Nat.div_add_mod] at h2

theorem checked {m d e : ℕ} (hm : 0 < m) (h : check m d e = true) :
    admissible (read m d) := by
  refine ⟨read m e, fun n => ?_, fun n => ?_⟩
  · simp [read, digit]
  · unfold check at h
    have ha := scan_at h (Nat.mod_lt n (by decide : 0 < conductor))
    have hh := beq_iff_eq.mp ha
    change digit m d (n % conductor) = raw m e steps (n % conductor) at hh
    rw [periodic_raw, show digit m d (n % conductor) = digit m d n by simp [digit]] at hh
    rw [read, hh, exact_raw hm]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
