module

public import ADSlope

/-! Selecting a dense coset and obtaining slope after translation (Sections 5 and 8). -/

public section
noncomputable section

namespace ApproximateDuality

open Classical
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Index the entire coset by elements of its direction. -/
theorem sum_coset {E : Type} [AddCommMonoid E] (w : G → E) (H : AddSubgroup G) (x : G) :
    (∑ z, if z - x ∈ H then w z else 0) = ∑ u : H, w (x + u) := by
  let s := Finset.univ.filter (fun z : G => z ∈ H)
  calc
    _ = ∑ z : G, if z ∈ H then w (x + z) else 0 :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => by simp)).symm
    _ = ∑ z ∈ s, w (x + z) := (Finset.sum_filter _ _).symm
    _ = _ := Finset.sum_subtype s (p := fun z => z ∈ H) (by simp [s]) (fun z => w (x + z))

/-- The mass of a coset is the sum of the translated mass function on its subgroup. -/
theorem cosetMass_translate (p : Law G) (H : AddSubgroup G) (x : G) :
    cosetMass p H x = ∑ u : H, p.mass (x + u) := sum_coset p.mass H x

/-- Condition on a coset with positive mass, translating its base point to zero. -/
@[expose] def pieceLaw (p : Law G) (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x) :
    Law H where
  mass u := p.mass (x + u) / cosetMass p H x
  nonneg u := div_nonneg (p.nonneg _) hx.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← cosetMass_translate, mul_inv_cancel₀ hx.ne']

/-- Lifting a coset test multiplies the conditional mass by the mass of the piece. -/
theorem pieceLaw_coset (p : Law G) (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x)
    (K : AddSubgroup H) (v : H) :
    cosetMass (pieceLaw p H x hx) K v =
      cosetMass p (K.map H.subtype) (x + v) / cosetMass p H x := by
  rw [cosetMass_translate, cosetMass_translate, div_eq_mul_inv, Finset.sum_mul]
  refine Fintype.sum_equiv (K.equivMapOfInjective H.subtype H.subtype_injective) _ _ ?_
  intro z
  simp [pieceLaw, add_assoc, div_eq_mul_inv]

/-- Maximizing mass times index to the power `a`, compared against a coset `y + V` of full
mass, supplies a piece with slope `a` and mass at least `|G : V|^a |G : H|^(-a)`. With
`V = ⊤` this is `exists_slope_piece`. -/
theorem exists_slope_piece_coset (p : Law G) (a : ℝ) (V : AddSubgroup G) (y : G)
    (hV : cosetMass p V y = 1) :
    ∃ (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x),
      (V.index : ℝ) ^ a * (H.index : ℝ) ^ (-a) ≤ cosetMass p H x ∧
        hasSlope (pieceLaw p H x hx) a := by
  let score := fun z : AddSubgroup G × G => cosetMass p z.1 z.2 * (z.1.index : ℝ) ^ a
  obtain ⟨⟨H, x⟩, _, h⟩ := Finset.exists_max_image Finset.univ score
    ⟨(V, y), Finset.mem_univ _⟩
  have hi : 0 < (H.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hv : 0 < (V.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hpow := Real.rpow_pos_of_pos hi a
  have hm : (V.index : ℝ) ^ a * (H.index : ℝ) ^ (-a) ≤ cosetMass p H x := by
    rw [Real.rpow_neg hi.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
    simpa [score, hV] using h (V, y) (Finset.mem_univ _)
  have hx := (mul_pos (Real.rpow_pos_of_pos hv a) (Real.rpow_pos_of_pos hi (-a))).trans_le hm
  refine ⟨H, x, hx, hm, fun K v => ?_⟩
  have hf : 0 < (K.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hs := h (K.map H.subtype, x + v) (Finset.mem_univ _)
  dsimp [score] at hs
  rw [K.index_map_of_injective H.subtype_injective, H.subtype_range, Nat.cast_mul,
    Real.mul_rpow hf.le hi.le, ← mul_assoc] at hs
  rw [pieceLaw_coset, Real.rpow_neg hf.le, div_le_iff₀ hx, mul_comm,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hf a)]
  exact le_of_mul_le_mul_right hs hpow

/-- Maximizing mass times index to the power α supplies a piece with slope α. -/
theorem exists_slope_piece (p : Law G) (a : ℝ) :
    ∃ (H : AddSubgroup G) (x : G) (hx : 0 < cosetMass p H x),
      (H.index : ℝ) ^ (-a) ≤ cosetMass p H x ∧ hasSlope (pieceLaw p H x hx) a := by
  simpa using exists_slope_piece_coset p a ⊤ 0 (by simp [cosetMass, p.total])

omit [AddCommGroup G] in
/-- Maximize excess over a target b. The maximizing restriction has mass at least δ
and every further restriction has average of modulus at least b when it has positive
mass. This replaces the successive removals in the printed partition argument. -/
theorem biased_restriction (p : Law G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {b δ : ℝ} (hb : 0 ≤ b) (hd : 0 < δ)
    (h : b + δ ≤ ‖∑ x, (p.mass x : ℂ) * f x‖) :
    ∃ r : Law G, (∀ z, δ * r.mass z ≤ p.mass z) ∧
      ∀ (A : G → Prop), b * (∑ z, if A z then r.mass z else 0) ≤
        ‖∑ z, if A z then (r.mass z : ℂ) * f z else 0‖ := by
  let w := fun z => (p.mass z : ℂ) * f z
  let score := fun S : Finset G => ‖∑ z ∈ S, w z‖ - b * ∑ z ∈ S, p.mass z
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image Finset.univ score
    ⟨∅, Finset.mem_univ _⟩
  let m := ∑ z ∈ S, p.mass z
  have hm : 0 ≤ m := Finset.sum_nonneg fun z _ => p.nonneg z
  have hδ : δ ≤ m := by
    have hc := hmax Finset.univ (Finset.mem_univ _)
    simp only [score, p.total, mul_one] at hc
    have hw : ‖∑ z ∈ S, w z‖ ≤ m := norm_sum_le_of_le S fun z _ => by
      unfold w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (p.nonneg z)]
      exact mul_le_of_le_one_right (p.nonneg z) (hf z)
    change b + δ ≤ ‖∑ x, w x‖ at h
    change _ ≤ ‖∑ z ∈ S, w z‖ - b * m at hc
    linarith [mul_nonneg hb hm]
  have hm' := hd.trans_le hδ
  let r : Law G :=
    { mass := fun z => if z ∈ S then p.mass z / m else 0
      nonneg := fun z => by split <;> simp [div_nonneg (p.nonneg z) hm]
      total := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hm'.ne' }
  refine ⟨r, fun z => ?_, fun A => ?_⟩
  · dsimp only [r]
    split
    · rw [← mul_div_assoc, div_le_iff₀ hm', mul_comm δ]
      exact mul_le_mul_of_nonneg_left hδ (p.nonneg _)
    · simpa using p.nonneg z
  · let T := S.filter A
    let U := S.filter (fun z => ¬A z)
    have ht : b * (∑ z ∈ T, p.mass z) ≤ ‖∑ z ∈ T, w z‖ := by
      have hc := hmax U (Finset.mem_univ _)
      unfold score at hc
      rw [← Finset.sum_filter_add_sum_filter_not S A w,
        ← Finset.sum_filter_add_sum_filter_not S A p.mass] at hc
      change ‖∑ z ∈ U, w z‖ - _ ≤ ‖(∑ z ∈ T, w z) + ∑ z ∈ U, w z‖ -
        b * ((∑ z ∈ T, p.mass z) + ∑ z ∈ U, p.mass z) at hc
      linarith [norm_add_le (∑ z ∈ T, w z) (∑ z ∈ U, w z)]
    have hs : (∑ z, if A z then r.mass z else 0) = (∑ z ∈ T, p.mass z) / m := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.univ_inter T, ← Finset.sum_ite_mem]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ S <;> by_cases ha : A z <;> simp [r, T, hz, ha, div_eq_mul_inv]
    have hw : (∑ z, if A z then (r.mass z : ℂ) * f z else 0) =
        (∑ z ∈ T, w z) / (m : ℂ) := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.univ_inter T, ← Finset.sum_ite_mem]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ S <;> by_cases ha : A z <;> simp [r, T, hz, ha, w, div_eq_mul_inv]
      ring
    rw [hs, hw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht hm

/-- One side of the biased product selection. The pointwise domination lets any event
on the piece be lifted to the original law with the same loss. -/
theorem biased_piece (p : Law G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hd : 0 < δ)
    (h : b + δ ≤ ‖∑ x, (p.mass x : ℂ) * f x‖) :
    ∃ (H : AddSubgroup G) (x : G) (u : Law H), hasSlope u a ∧
      (∀ z : H, δ * (H.index : ℝ) ^ (-a) * u.mass z ≤ p.mass (x + z)) ∧
      b ≤ ‖∑ z : H, (u.mass z : ℂ) * f (x + z)‖ := by
  obtain ⟨r, hr, hall⟩ := biased_restriction p f hf hb hd h
  obtain ⟨H, x, hx, hm, ha⟩ := exists_slope_piece r a
  refine ⟨H, x, pieceLaw r H x hx, ha, fun z => ?_, ?_⟩
  · refine le_trans ?_ (hr (x + z))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact (mul_le_mul_of_nonneg_right hm ((pieceLaw r H x hx).nonneg z)).trans_eq
      (mul_div_cancel₀ _ hx.ne')
  · have hpiece := hall (fun z => z - x ∈ H)
    change b * cosetMass r H x ≤ _ at hpiece
    rw [sum_coset (fun z => (r.mass z : ℂ) * f z) H x] at hpiece
    simp only [pieceLaw, Complex.ofReal_div, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hx]
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hx).mpr hpiece


/-- Both laws can be restricted while preserving a large joint bias. Applied with
δ = 2^(-h-2), this gives bias at least 2^(-h-1) and loses at most h + 2 + α log|G|
bits on each side when the groups have the same order. -/
theorem biased_pieces {D : Type} [Fintype D] [AddCommGroup D] (p : Law G) (r : Law D)
    (F : G → D → ℂ) (hF : ∀ x y, ‖F x y‖ ≤ 1) (a : ℝ) {δ : ℝ} (hd : 0 < δ)
    (h : 4 * δ ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * F x y‖) :
    ∃ (H : AddSubgroup G) (K : AddSubgroup D) (x : G) (y : D) (u : Law H) (v : Law K),
      hasSlope u a ∧ hasSlope v a ∧
      (∀ z : H, δ * (H.index : ℝ) ^ (-a) * u.mass z ≤ p.mass (x + z)) ∧
      (∀ w : K, δ * (K.index : ℝ) ^ (-a) * v.mass w ≤ r.mass (y + w)) ∧
      2 * δ ≤ ‖∑ z : H, ∑ w : K, (u.mass z : ℂ) * v.mass w * F (x + z) (y + w)‖ := by
  have bound : ∀ {I : Type} [Fintype I] (l : Law I) (f : I → ℂ),
      (∀ i, ‖f i‖ ≤ 1) → ‖∑ i, (l.mass i : ℂ) * f i‖ ≤ 1 := by
    intro I _ l f hf
    rw [← l.total]
    exact norm_sum_le_of_le _ fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (l.nonneg i)]
      exact mul_le_of_le_one_right (l.nonneg i) (hf i)
  let f := fun x => ∑ y, (r.mass y : ℂ) * F x y
  have h1 : 3 * δ + δ ≤ ‖∑ x, (p.mass x : ℂ) * f x‖ := by
    simpa only [f, Finset.mul_sum, mul_assoc, show 3 * δ + δ = 4 * δ by ring] using h
  obtain ⟨H, x, u, hu, hpu, h2⟩ := biased_piece p f
    (fun x => bound r _ (hF x)) a (by positivity) hd h1
  let g := fun y => ∑ z : H, (u.mass z : ℂ) * F (x + z) y
  have h3 : 2 * δ + δ ≤ ‖∑ y, (r.mass y : ℂ) * g y‖ := by
    simp only [f, Finset.mul_sum] at h2
    rw [Finset.sum_comm] at h2
    simpa only [g, Finset.mul_sum, mul_left_comm (r.mass _ : ℂ),
      show 2 * δ + δ = 3 * δ by ring] using h2
  obtain ⟨K, y, v, hv, hrv, h4⟩ := biased_piece r g
    (fun y => bound u _ (fun z => hF _ _)) a (by positivity) hd h3
  refine ⟨H, K, x, y, u, v, hu, hv, hpu, hrv, ?_⟩
  rw [Finset.sum_comm]
  simpa only [g, Finset.mul_sum, mul_assoc, mul_left_comm (v.mass _ : ℂ)] using h4

end ApproximateDuality
