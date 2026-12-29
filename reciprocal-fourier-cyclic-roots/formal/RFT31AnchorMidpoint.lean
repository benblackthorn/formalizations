module

public import RFT31AnchorParity
public import RFT31AnchorPooled
public import RFT31MinorPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {w x : ZMod n → ℂ} {ω : ℂ}

omit [NeZero n] in
theorem middle {p : ℕ} (hp : p.Prime) (hn : n = 2 * p)
    (h0 : w 0 = 1) (h1 : w (p : ZMod n) = (n : ℂ) + 1) : anchors w p := by
  have hd : p ∣ n := hn.symm ▸ (Nat.dvd_mul_left p 2)
  have hu : ¬p ∣ n + 1 := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
  exact ⟨1, n + 1, by simpa only [Nat.cast_one] using h0,
    by simpa only [Nat.cast_add, Nat.cast_one] using h1,
    hp.not_dvd_one, hu, Nat.prime_two.not_dvd_one⟩

theorem other_middle {p : ℕ} (hp : p.Prime) (hn : n = 2 * p)
    (h0 : profile ω x 0 = 1) (h1 : profile ω x (p : ZMod n) = (n : ℂ) + 1) :
    opposite ω x 0 = 1 ∧ opposite ω x (p : ZMod n) = (n : ℂ) + 1 := by
  have hne : (p : ZMod n) ≠ 0 := by
    intro he
    have hv := ZMod.val_natCast_of_lt (n := n) (a := p) (by have := hp.pos; omega)
    rw [he, ZMod.val_zero] at hv
    exact hp.ne_zero hv.symm
  constructor
  · rw [opposite, pooled, ite_eq_left rfl, h0]
    ring
  · rw [opposite, pooled, ite_eq_right hne, h1]
    ring

/-- A single row suffices. There need not be any mate. -/
theorem fixed_midpoint {p C : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    (hn : n = 2 * p) (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K) (hx : fixedOrder x C)
    (hw : ∀ k, profile ω x k ∈ K) (h0 : profile ω x 0 = 1)
    (h1 : profile ω x (p : ZMod n) = (n : ℂ) + 1) :
    connected K (profile ω x) ∧ connected K (opposite ω x) ∧
      controlled (equalFibre ω x) 0 C ∧ controlled (mateFibre x) 1 C := by
  obtain ⟨u, v⟩ := other_middle hp hn h0 h1
  have h := two_prime (individual hω hk (fixed_torsion hx) hw) hp ho hn
    (middle hp hn h0 h1)
  have g := two_prime (complement hω hk (fixed_torsion hx) hw) hp ho hn
    (middle hp hn u v)
  have hb := bound n ω K x C hω hk hx hw
  exact ⟨h, g, hb.1 h, hb.2 g⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
