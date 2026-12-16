module

public import ApproximateDuality

/-! Enlarging a constant rectangle for a unit-valued bicharacter. -/

public section
noncomputable section

namespace ApproximateDuality

variable {G D : Type} [AddCommGroup G]

/-- For each fixed second argument the first argument takes values in the unit circle.
The common kernel of any family of such maps is an additive subgroup. -/
private def commonKernel (e : G → D → ℂ) (hn : ∀ x y, ‖e x y‖ = 1)
    (he : ∀ x x' y, e (x + x') y = e x y * e x' y) (s : Set D) : AddSubgroup G where
  carrier := {x | ∀ y ∈ s, e x y = 1}
  zero_mem' := by
    intro y _
    have h := he 0 0 y
    rw [zero_add] at h
    have hnz : e 0 y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact mul_left_cancel₀ hnz (h.symm.trans (mul_one _).symm)
  add_mem' := by
    intro a b ha hb y hy
    rw [he, ha y hy, hb y hy, one_mul]
  neg_mem' := by
    intro a ha y hy
    have h := he (-a) a y
    rw [neg_add_cancel, ha y hy, mul_one] at h
    have hz := he 0 a y
    rw [zero_add, ha y hy, mul_one] at hz
    exact h.symm.trans hz.symm

/-- Equal values at two points force their difference into the character kernel. -/
private theorem diff_kernel (e : G → D → ℂ) (hn : ∀ x y, ‖e x y‖ = 1)
    (he : ∀ x x' y, e (x + x') y = e x y * e x' y) (x z : G) (y : D) :
    e (z - x) y = 1 ↔ e z y = e x y := by
  have hnz : e x y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  rw [← mul_left_inj' hnz, ← he, sub_add_cancel, one_mul]

/-- Every nonempty constant product is contained in constant cosets with orthogonal directions. -/
theorem extend_constant [AddCommGroup D] {e : G → D → ℂ} (hp : perfect e)
    {s : Set G} {t : Set D} {x : G} {y : D} (hx : x ∈ s) (hy : y ∈ t)
    (he : ∀ z ∈ s, ∀ w ∈ t, e z w = e x y) :
    ∃ (H : AddSubgroup G) (K : AddSubgroup D),
      (∀ z ∈ s, z - x ∈ H) ∧ (∀ w ∈ t, w - y ∈ K) ∧
      (∀ z w, z - x ∈ H → w - y ∈ K → e z w = e x y) ∧
      (∀ u ∈ H, ∀ v ∈ K, e u v = 1) := by
  obtain ⟨hn, hl, hr, _, _⟩ := hp
  let H := commonKernel e hn hl t
  let f := fun w z => e z w
  have fn : ∀ w z, ‖f w z‖ = 1 := fun w z => hn z w
  have fr : ∀ w w' z, f (w + w') z = f w z * f w' z := fun w w' z => hr z w w'
  let K := commonKernel f fn fr {z | z - x ∈ H}
  have first : ∀ z, z - x ∈ H → ∀ w ∈ t, e z w = e x y := by
    intro z hz w hw
    exact ((diff_kernel e hn hl x z w).mp (hz w hw)).trans (he x hx w hw)
  refine ⟨H, K, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw
    exact (diff_kernel e hn hl x z w).mpr ((he z hz w hw).trans (he x hx w hw).symm)
  · intro w hw z hz
    exact (diff_kernel f fn fr y w z).mpr
      ((first z hz w hw).trans (first z hz y hy).symm)
  · intro z w hz hw
    exact ((diff_kernel f fn fr y w z).mp (hw z hz)).trans (first z hz y hy)
  · intro u hu v hv
    have hvx : e x v = 1 := hv x (by change x - x ∈ H; simp)
    have hvu : e (u + x) v = 1 := hv (u + x) (by change u + x - x ∈ H; simpa)
    rwa [hl, hvx, mul_one] at hvu


/-- At full bias the phase equals its mean at every atom of positive probability. -/
theorem unit_mean {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (h : 1 ≤ ‖∑ i, (w i : ℂ) * u i‖) :
    ∀ i, 0 < w i → u i = ∑ j, (w j : ℂ) * u j := by
  let m := ∑ i, (w i : ℂ) * u i
  have hm : ‖m‖ = 1 := by
    apply le_antisymm _ h
    calc
      ‖m‖ ≤ ∑ i, w i := norm_sum_le_of_le _ fun i _ => by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      _ = 1 := ht
  have hab : ∑ i, w i * (u i * (starRingEnd ℂ) m).re = 1 := by
    have eq := Complex.mul_conj m
    conv_lhs at eq => lhs; unfold m
    rw [Finset.sum_mul, Complex.normSq_eq_norm_sq, hm, one_pow] at eq
    apply_fun Complex.re at eq
    simpa only [Complex.re_sum, mul_assoc, Complex.re_ofReal_mul, Complex.ofReal_re] using eq
  have hz : ∑ i, w i * Complex.normSq (u i - m) = 0 := by
    simp_rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, hu, hm, one_pow,
      mul_sub, mul_left_comm (w _) 2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hab, ht]
    norm_num
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * Complex.normSq (u i - m) :=
    fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _)
  intro i hi
  have z := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi.ne'))

/-- A coset containing the support has mass one. -/
theorem support_mass [Fintype G] (p : Law G) (H : AddSubgroup G) (x : G)
    (hs : ∀ z, 0 < p.mass z → z - x ∈ H) : cosetMass p H x = 1 := by
  unfold cosetMass
  rw [← p.total]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (p.nonneg z).eq_or_lt with h | h
  · simp [← h]
  · simp [hs z h]

/-- At h = 0 both sides of the rectangle retain the entire probability. -/
theorem full_bias_rectangle [AddCommGroup D] [Fintype G] [Fintype D]
    (p : Law G) (r : Law D) (e : G → D → ℂ) (hp : perfect e)
    (hb : 1 ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖) :
    rectangle p r e 0 := by
  let w : G × D → ℝ := fun xy => p.mass xy.1 * r.mass xy.2
  let u : G × D → ℂ := fun xy => e xy.1 xy.2
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, r.total, mul_one, p.total]
  have h : 1 ≤ ‖∑ i, (w i : ℂ) * u i‖ := by
    simpa only [Fintype.sum_prod_type, w, u, Complex.ofReal_mul] using hb
  have hm := unit_mean w (fun i => mul_nonneg (p.nonneg i.1) (r.nonneg i.2)) ht u
    (fun i => hp.1 _ _) h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (p.total.trans_ne one_ne_zero)
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (r.total.trans_ne one_ne_zero)
  have hx' := lt_of_le_of_ne (p.nonneg x) hx.symm
  have hy' := lt_of_le_of_ne (r.nonneg y) hy.symm
  obtain ⟨H, K, hH, hK, hc, _⟩ := extend_constant hp (s := {z | 0 < p.mass z})
    (t := {v | 0 < r.mass v}) hx' hy' (fun z hz v hv =>
      (hm (z, v) (mul_pos hz hv)).trans (hm (x, y) (mul_pos hx' hy')).symm)
  exact ⟨H, K, x, y, by rw [support_mass p H x hH, neg_zero, Real.rpow_zero],
    by rw [support_mass r K y hK, neg_zero, Real.rpow_zero], hc⟩

end ApproximateDuality
