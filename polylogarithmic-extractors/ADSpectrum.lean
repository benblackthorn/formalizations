module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
import ADProjection
import ADSpecMoment
import ADSelect
import ADHalving

/-! Iteration inside the large spectrum (Section 8.2). -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Restrict to a coset on the dual and project all the input laws onto its dual group.
The amount lost in the minimum is exactly the decrease in the order in bits. -/
theorem spectrum_project {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h9 : nineAt A) (hr : relativeAt B) {q : ℕ} (hq : 2 ≤ q)
    {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    (kill : ∀ x : G, q • x = 0) {e : G → D → ℂ} (he : perfect e)
    {k : ℕ} (hk : 1 ≤ k) (p : Fin k → Law G) (s M b u : ℝ) (hs : 1 ≤ s)
    (hM : ∀ H, M ≤ costM p s H) (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (W : AddSubgroup D) (w : D) (r : Law W)
    (hrb : isSpread r b) (hd : bits (Fintype.card G) - M ≤ -bits (∑ z, r.mass z ^ 2))
    (hbig : ∀ y : W, 0 < r.mass y → (2 : ℝ) ^ (-u) ≤
      ‖weightedCoeff e (sumLaw p) f (w + (y : D))‖) :
    logSize W - (bits (Fintype.card G) - M) ≤ (q : ℝ) ^ (A + B + 12) * s * u / (2 * b) := by
  let φ := QuotientAddGroup.mk' (he.annLeft W)
  have hsφ := QuotientAddGroup.mk'_surjective (he.annLeft W)
  have hkill : ∀ z : G ⧸ he.annLeft W, q • z = 0 := by
    intro z
    obtain ⟨x,rfl⟩ := hsφ z
    rw [← map_nsmul, kill, map_zero]
  obtain ⟨g,hg,hg'⟩ := he.restrict_coeff W w (sumLaw p) f hf
  have hpair := he.restrict_perfect W
  refine spectrum_step hA hB h9 hr hq hkill hpair hk (fun i => imageLaw (p i) φ) s _ b u
    hs ?_ hb hb1 hu g hg r hrb ?_ ?_
  · intro H
    rw [costM_image φ hsφ, hpair.card_eq, logSize, Nat.card_eq_fintype_card]
    linarith only [hM (H.comap φ)]
  · rw [logSize, Nat.card_eq_fintype_card]
    linarith only [hd]
  · intro y hy
    rw [sumLaw_image, hg']
    exact hbig y hy

/-- One retained coset at a time, halving the surplus of its log size over the gap g. -/
theorem spectrum_of_relative {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h9 : nineAt A) (hr : relativeAt B) : spectrumAt (A+B+12) := by
  intro q hq G D _ _ _ _ kill e he k hk p s M hs hM0 hM f hf u hu S hS K
  let g := bits (Fintype.card G) - M
  have hK : 0 < K := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hq0 _) (zero_lt_one.trans_le hs)) hu
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (g + (A+B+12) * K * bits (2+M/K))
  let Q := fun v x : ℝ => ∃ (V : AddSubgroup D) (y : D) (T : Finset D),
    T.Nonempty ∧ T ⊆ S ∧ (∀ z ∈ T, z - y ∈ V) ∧ logSize V = v ∧ bits (T.card : ℝ) = x
  have start : Q (g + M) (bits (S.card : ℝ)) := by
    refine ⟨⊤,0,S,hne,Finset.Subset.refl _,fun _ _ => trivial,?_,rfl⟩
    simp [logSize, g, he.card_eq, Nat.card_eq_fintype_card]
  have size (v x : ℝ) (h : Q v x) : x ≤ v := by
    obtain ⟨V,y,T,ht,_,hv,rfl,rfl⟩ := h
    exact bits_card_le_coset T ht V y hv
  have step (v x : ℝ) (h : Q v x) (hx : g + K < x) :
      ∃ v' x', Q v' x' ∧ x - K ≤ x' ∧ v' - g ≤ (v - g) / 2 := by
    have hxv := size v x h
    obtain ⟨V,y,T,ht,hts,hv,rfl,rfl⟩ := h
    have hvg : 0 < logSize V - g := by linarith
    let b := K / (logSize V - g)
    have hb : 0 < b := div_pos hK hvg
    have hb1 : b < 1 := (div_lt_one hvg).mpr (by linarith)
    have hK' : b * (logSize V - g) = K := div_mul_cancel₀ K hvg.ne'
    obtain ⟨W,w,U,r,hU,huT,hw,hl,hrb,hsupp,hent⟩ := select_subcoset T ht V y hv b
    have hwg : g < logSize W := by
      by_contra! hle
      have hwU := bits_card_le_coset U hU W w hw
      linarith only [hx,hl,hK',hwU,mul_nonneg (sub_nonneg.mpr hb1.le) (sub_nonneg.mpr hle)]
    have hl' : bits (T.card : ℝ) - K ≤ bits (U.card : ℝ) := by
      linarith only [hl,hK',mul_pos hb (sub_pos.mpr hwg)]
    have hg : g ≤ -bits (∑ z, r.mass z ^ 2) := by linarith only [hl',hx,hent]
    refine ⟨_,_,⟨W,w,U,hU,huT.trans hts,hw,rfl,rfl⟩,hl',?_⟩
    have hcut := spectrum_project hA hB h9 hr hq kill he hk p s M b u hs hM hb hb1.le hu
      f hf W w r hrb hg (fun z hz => hS _ (hts (hsupp z hz)))
    refine hcut.trans_eq ?_
    change K / (2*b) = (logSize V - g) / 2
    rw [div_eq_iff (by positivity : 2*b ≠ 0)]
    linarith only [hK']
  have h := spectrum_halving Q g M K _ hM0 hK start size step
  have hx : 0 ≤ bits (2 + M/K) := bits_nonneg (by linarith [div_nonneg hM0 hK.le])
  have hb : 4 * K ≤ (A+B+12) * K := mul_le_mul_of_nonneg_right (by linarith) hK.le
  rw [← rpow_bits (by exact_mod_cast hne.card_pos : 0 < (S.card : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hb hx) g))

end ApproximateDuality
