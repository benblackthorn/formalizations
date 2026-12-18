module

public import ConductorDescent.Applications.PureAt
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Applications.SignClasses
import ConductorDescent.Applications.DyadicPowers
import ConductorDescent.Applications.OrientedRelation
import ConductorDescent.Applications.PowerLabels
import ConductorDescent.Applications.LabelBound

/-!
# Large primes via the diagonal cut

If order ten is pure then changing the signs of all nonidentity
labels is impossible on an impure split pair of order 5q for
an odd prime q distinct from five. A ratio relation supplies
compatible angles at a multiplier no larger than 128.
-/

public section

namespace ConductorDescent

private theorem signed_row {ι : Type*} {W : ι → ℂ} {q : ℕ}
    (hw : IsRow (5 * q) W) : IsRow (10 * q) (flipOutside W) := by
  intro x
  have hs : labelSign (W x ^ 5) ^ 2 = 1 := by unfold labelSign; split <;> norm_num
  change (labelSign (W x ^ 5) * W x) ^ (10 * q) = 1
  rw [mul_pow, show 10 * q = 2 * (5 * q) by omega, pow_mul, hs, one_pow, one_mul,
    pow_mul, pow_right_comm, show W x ^ (5 * q) = 1 from hw x, one_pow]

private theorem clean_row {ι : Type*} {W : ι → ℂ} {q : ℕ}
    (ho : Odd q) (hw : IsRow (5 * q) W) (hf : IsRow (5 * q) (flipOutside W)) :
    IsRow 5 W := by
  intro x
  change W x ^ 5 = 1
  by_contra he
  have ht : (labelSign (W x ^ 5) * W x) ^ (5 * q) = 1 := hf x
  rw [labelSign, ite_eq_right he, mul_pow, show W x ^ (5 * q) = 1 from hw x, mul_one,
    pow_mul, show (-1 : ℂ) ^ 5 = -1 by norm_num, ho.neg_one_pow] at ht
  norm_num at ht

/-- Any prime above 128 can be removed using only the test at ten. -/
theorem large_prime_purity (h₂ : PureAt 2) {q : ℕ} (hq : q.Prime) (hl : 128 < q) :
    PureAt q := by
  intro A B hp ha hb
  have hc : q.Coprime 5 := hq.coprime_iff_not_dvd.mpr fun hd =>
    hl.not_ge ((Nat.le_of_dvd (by decide : 0 < 5) hd).trans (by decide))
  by_cases hs : RatioFree (labels A ∪ labels B)
  · obtain ⟨hu, hv⟩ := (hp.flip hs).remove_sign h₂ hc (signed_row ha) (signed_row hb)
    have ho := hq.odd_of_ne_two (by omega)
    exact ⟨clean_row ho ha hu, clean_row ho hb hv⟩
  unfold RatioFree at hs
  push Not at hs
  obtain ⟨x, hx, y, hy, z, hz, gx, gy, gz, he⟩ := hs
  have hw := powers_of_labels ha hb
  have hu (w : ℂ) (h : w ∈ labels A ∪ labels B) : ‖w‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (hw _ h) hq.ne_zero
  have h₃ : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr fun hd =>
    hl.not_ge ((Nat.le_of_dvd (by decide : 0 < 3) hd).trans (by decide))
  have g₃ : z ^ 3 ≠ 1 := fun h =>
    gz ((pow_eq_one_iff_of_coprime h₃).mp ⟨hw _ hz, h⟩)
  obtain ⟨d, hd, hd', f, hf⟩ := related_angles (b := 3)
    (hp.label_bound (by decide)) hu hx hy hz gx gy g₃ he
  exact pure_of_compatible h₂ hq hc hp (joint_alphabet.mpr ⟨ha, hb⟩)
    hf.compatible.rows hd (hd'.trans_lt hl)

end ConductorDescent
