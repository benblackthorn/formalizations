module

public import RFT31A31Offsets

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

private theorem shortened31 {n t p : ℕ} {v : ℂ}
    (hv : IsPrimitiveRoot v n) (ht : 0 < t) (hn : n = t*p) :
    IsPrimitiveRoot (v^t) p := by
  constructor
  · rw [← pow_mul, ← hn]
    exact hv.pow_eq_one
  · intro i e
    rw [← pow_mul] at e
    obtain ⟨k,hk⟩ := hv.dvd_of_pow_eq_one (t*i) e
    refine ⟨k, mul_left_cancel₀ ht.ne' ?_⟩
    rw [hk, hn, Nat.mul_assoc]

/-- No automorphism theorem is being assumed globally. This arithmetic
lemma excludes every excess order for ONE polynomial fixed on its orbit. -/
theorem fixed_divides31 {n : ℕ} {v : ℂ} (hn : 0 < n)
    (hv : IsPrimitiveRoot v n) (hfix : fixed31 n v) : n ∣ 78 := by
  by_contra bad
  obtain ⟨p,t,L,hp,ht,hnt,hs,hL,hsmall⟩ := excess31 hn bad
  obtain ⟨a,b,c,hb,hx,hr⟩ := hfix
  let s := t*L
  let w := v^s
  have tn : t ∣ s := ⟨L,rfl⟩
  have nz : v ≠ 0 := hv.ne_zero hn.ne'
  have hw : IsPrimitiveRoot w p := by
    change IsPrimitiveRoot (v^(t*L)) p
    rw [pow_mul]
    exact (shortened31 hv ht hnt).pow_of_coprime L hL
  have advance (i : ℕ) (hi : Nat.Coprime (1+s*i) p) :
      root31 a b c (v*w^i) := by
    have si : s ∣ s*i := ⟨i,rfl⟩
    have unit : Nat.Coprime (1+s*i) n := by
      rw [hnt]
      exact (next_unit31 (dvd_trans tn si)).mul_right hi
    have h := hr (s*i) (dvd_trans hs si) unit
    rw [pow_add, pow_one, pow_mul] at h
    exact h
  have smallDiv (h : p ≤ 3) : p ∣ s := dvd_trans (hsmall h) tn
  by_cases e : p = 2
  · have hs₂ : p ∣ s*1 := dvd_trans (smallDiv (by omega)) (show s ∣ s*1 from ⟨1,rfl⟩)
    have hy := advance 1 (next_unit31 hs₂)
    rw [pow_one] at hy
    have hw₂ : w^2 = 1 := by rw [← e]; exact hw.pow_eq_one
    exact no_opposite31 hb nz (hw.ne_one hp.one_lt) hw₂ hx hy
  have h2 := hp.two_le
  obtain ⟨i,j,hi,hij,hj,ui,uj⟩ :=
    two_offsets31 (s:=s) hp (by omega) (fun h => smallDiv (by omega))
  have sep (k l : ℕ) (hk : k < l) (hl : l < p) : v*w^k ≠ v*w^l := by
    intro h
    have ke := hw.pow_inj (lt_trans hk hl) hl (mul_left_cancel₀ nz h)
    exact (ne_of_lt hk) ke
  refine no_triangle31 hb hx (advance i ui) (advance j uj) ?_ ?_ (sep i j hij hj)
  · simpa only [pow_zero, mul_one] using sep 0 i hi (lt_trans hij hj)
  · simpa only [pow_zero, mul_one] using sep 0 j (lt_trans hi hij) hj

theorem actual_order31 {v : ℂ} (hv : ∃ n : ℕ, 0 < n ∧ v^n = 1) :
    ∃ n : ℕ, 0 < n ∧ IsPrimitiveRoot v n := by
  obtain ⟨m,hm,he⟩ := hv
  have h := IsPrimitiveRoot.orderOf v
  obtain ⟨k,hk⟩ := h.dvd_of_pow_eq_one m he
  refine ⟨orderOf v, ?_, h⟩
  by_contra hn
  rw [show orderOf v = 0 by omega, zero_mul] at hk
  omega

end RFT31.OriginalSix.Pilot
