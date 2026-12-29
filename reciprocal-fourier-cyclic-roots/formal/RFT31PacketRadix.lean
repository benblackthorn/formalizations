module

public import RFT31PacketCheck

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

variable {b k : ℕ} {f g : ℕ → ℕ}

theorem step_code (b : ℕ) (f : ℕ → ℕ) :
    code (b+1) f = f 0 + 64 * code b (tail f) := by rfl

theorem zero_code (b : ℕ) : code b (fun _ => 0) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change 0 + 64 * code b (fun _ => 0) = 0
    rw [ih]

theorem add_code (b : ℕ) (f g : ℕ → ℕ) :
    code b (plus f g) = code b f + code b g := by
  induction b generalizing f g with
  | zero => rfl
  | succ b ih =>
    change f 0 + g 0 + 64 * code b (plus (tail f) (tail g)) =
      f 0 + 64 * code b (tail f) + (g 0 + 64 * code b (tail g))
    rw [ih]
    omega

theorem single_code (h : k < b) : code b (single k) = 64 ^ k := by
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    cases k with
    | zero =>
      have he : tail (single 0) = fun _ => 0 := by funext j; simp [tail, single]
      rw [step_code, he, zero_code]; rfl
    | succ k =>
      have he : tail (single (k+1)) = single k := by funext j; simp [tail, single]
      rw [step_code, he, ih (k := k) (by omega), pow_succ']
      simp [single]

theorem no_carry (hf : ∀ j < b, f j < 64) (hg : ∀ j < b, g j < 64)
    (he : code b f = code b g) : ∀ j < b, f j = g j := by
  induction b generalizing f g with
  | zero => intro j hj; omega
  | succ b ih =>
    rw [step_code, step_code] at he
    have h0 := hf 0 (by omega)
    have h1 := hg 0 (by omega)
    have hu : code b (tail f) = code b (tail g) := by omega
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      exact ih (f := tail f) (g := tail g) (fun i hi => hf (i+1) (by omega))
        (fun i hi => hg (i+1) (by omega)) hu j (by omega)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
