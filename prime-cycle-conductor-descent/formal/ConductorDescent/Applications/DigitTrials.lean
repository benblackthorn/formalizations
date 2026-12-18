module

public import ConductorDescent.Applications.DigitScreen

/-!
# Enumerating free assignments

As long as a position is present, either its free count is
examined and all its assignments are tested or it is passed
into the next group. Leftover positions prevent acceptance.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Check each assignment to d free coordinates. -/
@[expose]
def trials (w q k e d : ℕ) (A Q P : ℕ → Lanes) (b : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    screen w q (k + e) (candidate w q k d A P c) Q 32 b &&
    trials w q k e d A Q P b c

/-- Group the remaining positions by the number of free coordinates. -/
@[expose]
def sweep (w q k e : ℕ) (A Q P : ℕ → Lanes) : ℕ → ℕ → Bool
  | 0, b => b == 0
  | d + 1, b =>
    let g := tally (w * q) P k d
    let a := b &&& g
    (a == 0 || trials w q k e d A Q P a (5 ^ d)) &&
    sweep w q k e A Q P d (dropBits g b)

/-- Positions with no pivot in the last column. -/
@[expose]
def active (w k : ℕ) (P : ℕ → Lanes) : ℕ := dropBits (hit w P k) (mask w)

variable {w p q o k e m d b : ℕ} {A Q P M : ℕ → Lanes} {y z : Word}

private theorem trial_checked {n : ℕ} (h : trials w q k e d A Q P b n = true) :
    ∀ c < n, screen w q (k + e) (candidate w q k d A P c) Q 32 b = true := by
  induction n with
  | zero => intro; omega
  | succ n ih =>
    rw [trials, Bool.and_eq_true] at h
    intro c hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hl | rfl
    · exact ih h.2 c hl
    exact h.1

private theorem trial_fails (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q)
    (hz : Products (k + e) z y) (hs : Satisfies w p (triangle (k + e)) 32 Q z)
    (hm : Satisfies (w * q) (o * w + p) (k + 1) m M (augment k y))
    (hf : free (w * q) (o * w + p) (pivot (w * q) (k + 1) m M) k = d)
    (hb : b.testBit (o * w + p) = true) :
    ¬trials w q k e d A Q (pivot (w * q) (k + 1) m M) b (5 ^ d) = true := by
  intro ht
  obtain ⟨c, hc, hx⟩ := h.candidate hp ho hm hf.le
  exact Bool.false_ne_true ((survives hp ho hx hz hs hb).symm.trans (trial_checked ht c hc))

theorem TailAt.sweep_fails (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q)
    (hz : Products (k + e) z y) (hs : Satisfies w p (triangle (k + e)) 32 Q z)
    (hm : Satisfies (w * q) (o * w + p) (k + 1) m M (augment k y))
    (hb : b.testBit (o * w + p) = true) :
    ¬sweep w q k e A Q (pivot (w * q) (k + 1) m M) d b = true := by
  induction d generalizing b with
  | zero => simp [sweep, marked hb]
  | succ d ih =>
    intro ht
    rw [sweep, Bool.and_eq_true, Bool.or_eq_true] at ht
    by_cases he : free (w * q) (o * w + p) (pivot (w * q) (k + 1) m M) k = d
    · have htally := (tally_bit (field_bound hp ho)).mpr he
      have hx : (b &&& tally (w * q) (pivot (w * q) (k + 1) m M) k d).testBit
          (o * w + p) = true := by rw [Nat.testBit_and, hb, htally]; rfl
      rcases ht.1 with hn | hn
      · exact marked hx (eq_of_beq hn)
      exact trial_fails h hp ho hz hs hm he hx hn
    exact ih (kept (mt (tally_bit (field_bound hp ho)).mp he) hb) ht.2

end ConductorDescent.DigitCheck
