module

public import RFT31ShortMissing
public import RFT31ShortTransfer
public import RFT31ShortPrime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem all_moments (hp : p.Prime) (he : 0 < e) (hor : p ∣ e ∨ s.card < p)
    (hz : ∀ i ∈ s, z i ^ (e * p) = 1) (hw : weighted s a z = 0)
    (j : ℕ) (hj : j < p) : moment s a z e j = 0 := by
  have hn := Nat.mul_pos he hp.pos
  by_cases hb : (1 + e * j).Coprime (e * p)
  · exact transfer hn hz hw hb
  have hl := hor.resolve_left (bad_index hp hb).1
  obtain ⟨t, ht, hs⟩ := absent_zero hp.pos hz a hl
  have heq : (∑ i ∈ Finset.range p, moment s a z e i / t ^ i) =
      moment s a z e j / t ^ j := by
    rw [Finset.sum_eq_single j]
    · intro i hi hij
      have hgood : (1 + e * i).Coprime (e * p) := by
        by_contra h
        exact hij (unique_bad hp (Finset.mem_range.mp hi) hj h hb)
      have ha : moment s a z e i = 0 := transfer hn hz hw hgood
      rw [ha, zero_div]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hj))
  exact (div_eq_zero_iff.mp (heq.symm.trans hs)).resolve_right (pow_ne_zero _ ht)

theorem mid_zero (hp : p.Prime) (he : 0 < e) (hor : p ∣ e ∨ s.card < p)
    (hz : ∀ i ∈ s, z i ^ (e * p) = 1) (hw : weighted s a z = 0)
    {t : ℂ} (ht : t ^ p = 1) : weighted (piece s z e t) a z = 0 := by
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_right_cancel₀ hn
  rw [zero_mul, ← filter_identity hp.pos hz a ht]
  refine Finset.sum_eq_zero ?_
  intro j hj
  rw [all_moments hp he hor hz hw j (Finset.mem_range.mp hj), zero_div]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
