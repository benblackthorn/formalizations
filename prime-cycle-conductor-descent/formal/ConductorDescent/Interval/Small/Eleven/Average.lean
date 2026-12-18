module

public import ConductorDescent.Interval.Small.Eleven.Products

/-!
# An exact product of three active coefficients
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


theorem trace_sum [NeZero k] (z : ℂ) :
    (∑ u : (ZMod k)ˣ, (z ^ (u : ZMod k).val).re) =
      k.totient * (rootUnitMean k z).re := by
  have nz : (k.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos k)).ne'
  have h := congrArg Complex.re
    (mul_div_cancel₀ (∑ u : (ZMod k)ˣ, rootUnitPower z u) nz)
  simpa [rootUnitMean,rootUnitPower,Complex.mul_re,Complex.re_sum] using h.symm

theorem Wave.average [NeZero k] (h : Wave k q A B W) :
    42 * ((live W).card : ℝ) - 216 ≤
      11 * ∑ x ∈ live W, ∑ y ∈ line (live W) x, (rootUnitMean k (ElevenSites.triple W x y)).re := by
  have all := sum_le_sum (s := univ) fun u (_ : u ∈ univ) =>
    h.estimate (ZMod.val_coe_unit_coprime (u : (ZMod k)ˣ))
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,← mul_sum] at all
  simp only [Complex.re_sum] at all
  conv_rhs at all =>
    rhs
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  simp only [trace_sum,← mul_sum] at all
  apply le_of_mul_le_mul_left _ (show 0 < (k.totient : ℝ) by
    exact_mod_cast Nat.totient_pos.mpr h.odd.pos)
  simpa only [mul_left_comm 11 (k.totient : ℝ)] using all

theorem lower_count (m : ℕ) (lo : 6 ≤ m) (hi : m ≤ 10) :
    11 * ((m : ℝ) * m - 10) < 8 * (42 * m - 216) := by
  interval_cases m <;> norm_num

theorem Wave.hit (h : Wave k q A B W) (some : (live W).Nonempty) :
    ∃ x ∈ live W, ∃ y ∈ line (live W) x, ElevenSites.triple W x y = 1 := by
  let : NeZero k := ⟨h.odd.pos.ne'⟩
  by_contra! miss
  have lo := h.many some
  have count := supported h.size lo (fun e => member.mp e h.zero)
  have high := sum_le_sum (s := live W) (fun x hx =>
    sum_le_sum (s := line (live W) x) (fun y hy =>
      (letter_bounds h.odd (h.triple hx hy) (miss x hx y hy)).2))
  simp only [sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum] at high
  have bound := h.average
  have cap : (↑(∑ x ∈ live W, (line (live W) x).card) : ℝ) + 10 ≤
      ((live W).card : ℝ) * (live W).card := by exact_mod_cast count
  linarith only [bound,high,cap,lower_count _ lo h.bound]

end ConductorDescent.Interval.Small.ElevenSites
