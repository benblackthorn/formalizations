module

public import ApproximateDuality
import ADResults
import ADSigned
import ADWeighted

/-! # Proofs of the pairing claims of Sections 3.1 and 5

Each claim of `ApproximateDuality` is proved by a theorem `*_verified` whose type is the
statement itself. The proofs apply the integrated results:

* `slope-image` and `slope-entropy`: `cosetMass_image`, `slope_image`, `slope_entropy`;
* `binary-shortcut`: `binary_spread` with `compression_holds`;
* `moments` and `jensen`: `perfect.bias_pow_le_signed`, `perfect.norm_sum_real_mul_le` and
  `jensen_of_nine`, after identifying the printed law of `(t/2)(X - X')` with the signed sum
  law `signedMass p (halfSigns k)` through their Fourier coefficients (`sum_halfDiff_mul`);
* `lengthad`: `least_even_length`;
* `descent`: `biased_pieces`, `quotient_bias`, `slope_image`, `shrink_of_nine` for one step and
  `large_of_spread` for the cost;
* `near-unit`: `duality_holds` and `unit_mean`;
* `weighted-small`: `weighted_small` and `large_of_spread`. -/

public section
noncomputable section

open Classical ComplexConjugate

namespace ApproximateDuality.Pairing

/-! ### The law of `(k)(X - X')` and the expectation `E χ(A, B)` -/

section Moments

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
  {e : G → D → ℂ}

omit [Fintype D] in
/-- The printed law `z ↦ ∑ₓ P(x) P(x - z)` of `A = kX - kX'`, where `P` is the law of `kX`, has
the same Fourier coefficients as the signed sum law `signedMass p (halfSigns k)`: both equal
`|E e(X, y)|^(2k)`. -/
private theorem sum_halfDiff_mul (he : perfect e) (p : Law G) (k : ℕ) (y : D) :
    ∑ z, ((∑ x, sumMass (fun _ : Fin k => p) x * sumMass (fun _ : Fin k => p) (x - z) : ℝ) : ℂ) *
        e z y =
      ∑ z, (signedMass p (halfSigns k) z : ℂ) * e z y := by
  set S := sumMass (fun _ : Fin k => p) with hS
  have hR : ((‖∑ x, (p.mass x : ℂ) * e x y‖ ^ (k + k) : ℝ) : ℂ) =
      ∑ w, (signedMass p (halfSigns k) w : ℂ) * e w y :=
    he.swap.norm_pow_eq_sum p k y
  have hφ : ∑ x, (S x : ℂ) * e x y = (∑ x, (p.mass x : ℂ) * e x y) ^ k := by
    have h := he.coeff_power p k y
    simpa only [weightedCoeff, sumLaw_mass, mul_one] using h
  have hx : ∀ x, ∑ z, ((S x * S (x - z) : ℝ) : ℂ) * e z y =
      (S x : ℂ) * e x y * conj (∑ u, (S u : ℂ) * e u y) := by
    intro x
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => ?_
    rw [Equiv.subLeft_apply, map_mul, Complex.conj_ofReal, he.sub_left, map_mul,
      Complex.conj_conj]
    push_cast
    linear_combination (-((S x : ℂ) * S (x - z) * e z y)) * he.mul_conj x y
  have hL : ∑ z, ((∑ x, S x * S (x - z) : ℝ) : ℂ) * e z y =
      (∑ x, (S x : ℂ) * e x y) * conj (∑ u, (S u : ℂ) * e u y) := by
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hx x]
  rw [← hR, hL, hφ, Complex.mul_conj', norm_pow]
  push_cast
  ring

/-- `E χ(A, B)` for `A = kX - kX'` and `B = mY - mY'`, written with the printed laws, equals the
expectation of the pairing on the signed sum laws. -/
private theorem halfDiff_bias_eq (he : perfect e) (p : Law G) (r : Law D) (k m : ℕ) :
    ∑ z, ∑ w,
        ((∑ x, sumMass (fun _ : Fin k => p) x * sumMass (fun _ : Fin k => p) (x - z) : ℝ) : ℂ) *
        ((∑ y, sumMass (fun _ : Fin m => r) y * sumMass (fun _ : Fin m => r) (y - w) : ℝ) : ℂ) *
        e z w =
      ∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w := by
  set A := fun z => ∑ x, sumMass (fun _ : Fin k => p) x * sumMass (fun _ : Fin k => p) (x - z)
  set B := fun w => ∑ y, sumMass (fun _ : Fin m => r) y * sumMass (fun _ : Fin m => r) (y - w)
  have hB : ∀ z : G, ∑ w, (B w : ℂ) * e z w = ∑ w, (signedMass r (halfSigns m) w : ℂ) * e z w :=
    fun z => sum_halfDiff_mul he.swap r m z
  have hA : ∀ w : D, ∑ z, (A z : ℂ) * e z w = ∑ z, (signedMass p (halfSigns k) z : ℂ) * e z w :=
    fun w => sum_halfDiff_mul he p k w
  calc ∑ z, ∑ w, (A z : ℂ) * (B w : ℂ) * e z w
      = ∑ z, (A z : ℂ) * ∑ w, (signedMass r (halfSigns m) w : ℂ) * e z w := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← hB z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w, (signedMass r (halfSigns m) w : ℂ) * ∑ z, (A z : ℂ) * e z w := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [hA, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-- The expectation of the pairing on the two signed sum laws is real and nonnegative: it equals
its absolute value. -/
private theorem signed_bias_real (he : perfect e) (p : Law G) (r : Law D) (k m : ℕ) :
    ∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w =
      ((‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w *
        e z w‖ : ℝ) : ℂ) := by
  rw [← he.sum_signedMass_mul_norm_pow p r k m, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.ofReal_mul, he.norm_pow_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The operator norm bound for `E χ(A, B)` in bits: it is at most
`2^((n - H₂((k+k)X) - H₂((m+m)Y))/2)`. -/
private theorem signed_bias_le_rpow (he : perfect e) (p : Law G) (r : Law D) (k m : ℕ) :
    ‖∑ z, ∑ w, (signedMass p (halfSigns k) z : ℂ) * signedMass r (halfSigns m) w * e z w‖ ≤
      (2 : ℝ) ^ ((bits (Fintype.card G) -
        -bits (∑ z, sumMass (fun _ : Fin (k + k) => p) z ^ 2) -
        -bits (∑ w, sumMass (fun _ : Fin (m + m) => r) w ^ 2)) / 2) := by
  refine (he.norm_sum_real_mul_le _ _).trans (le_of_eq ?_)
  rw [sum_signedMass_sq, sum_signedMass_sq, ← he.card_eq]
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hc₁ := sum_sq_mass_pos (sumLaw (fun _ : Fin (k + k) => p))
  have hc₂ := sum_sq_mass_pos (sumLaw (fun _ : Fin (m + m) => r))
  simp only [sumLaw_mass] at hc₁ hc₂
  rw [← two_rpow_bits_div_two hN, ← two_rpow_bits_div_two hc₁, ← two_rpow_bits_div_two hc₂,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 1
  ring

end Moments

/-! ### The descent step -/

/-- The selected piece loses at most `h + 3 + α n` bits: `h + 2` from the bias and at most `α n`
from the index of its subgroup, with one bit to spare. -/
private theorem piece_bound {G : Type} [Fintype G] [AddCommGroup G] (H : AddSubgroup G) {h α n : ℝ}
    (hα : 0 ≤ α) (hn : bits (Fintype.card G) ≤ n) :
    (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ (2 : ℝ) ^ (-(h + 2)) * (H.index : ℝ) ^ (-α) := by
  have hi : 0 < (H.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  have hb : bits H.index ≤ n := by
    rw [bits_index]
    linarith [logSize_nonneg H]
  rw [show -(h + 3 + α * n) = -(h + 2) + (-1 + -(α * n)) by ring, Real.rpow_add two_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_rhs => lhs; rw [← rpow_bits hi]
  rw [← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith [mul_le_mul_of_nonneg_left hb hα])

/-! ### The claims -/

/-- Claim `slope-image`, from `cosetMass_image`, `AddSubgroup.index_comap_of_surjective` and
`slope_image`. -/
theorem slopeImage_verified : slopeImage := by
  intro G G' _ _ _ _ φ hφ p P hP
  have hcm : ∀ (B : AddSubgroup G') y, cosetMass P B y = cosetMass (imageLaw p φ) B y := by
    intro B y
    simp only [cosetMass, hP, imageLaw]
  refine ⟨fun B x => ⟨(hcm B (φ x)).trans (cosetMass_image p φ B x),
    B.index_comap_of_surjective hφ⟩, fun α _ _ hs B y => ?_⟩
  rw [hcm]
  exact slope_image (p := p) (a := α) hs φ hφ B y

/-- Claim `slope-entropy`, from `slope_entropy`. -/
theorem slopeEntropy_verified : slopeEntropy :=
  fun _ _ _ p α _ _ hs B => slope_entropy (p := p) (a := α) hs B

/-- Claim `binary-shortcut`, from `binary_spread` and `compression_holds`. -/
theorem binaryShortcut_verified : binaryShortcut := by
  obtain ⟨K, hK, hb⟩ := binary_spread compression_holds
  refine ⟨K, hK, fun G _ _ kill p α hα _ hs t ht => hb G kill p α t hα hs ?_⟩
  rw [div_le_iff₀ hα] at ht
  linarith

/-- Claim `moments`, from `perfect.bias_pow_le_signed` and the operator norm bound
`perfect.norm_sum_real_mul_le`. -/
theorem moments_verified : moments := by
  intro G D _ _ _ _ e he p r f g hf hg a b _ ha _ hb
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  dsimp only
  rw [show (k + k) / 2 = k by omega, show (m + m) / 2 = m by omega, halfDiff_bias_eq he p r k m]
  exact ⟨signed_bias_real he p r k m, he.bias_pow_le_signed p r f g hf hg k m,
    signed_bias_le_rpow he p r k m⟩

/-- Claim `jensen`, from `nine_holds` and `jensen_of_nine`. -/
theorem jensen_verified : jensen := by
  obtain ⟨C₀, hC₀, h9⟩ := nine_holds
  refine ⟨C₀, hC₀, fun q hq G D _ _ _ _ kill e he p r f g hf hg α₁ α₂ ha₁ _ ha₂ _ hp hr
    t₁ t₂ ht₁ ht₂ hk hk' => ?_⟩
  obtain ⟨k, rfl⟩ := ht₁
  obtain ⟨m, rfl⟩ := ht₂
  dsimp only
  rw [show (k + k) / 2 = k by omega, show (m + m) / 2 = m by omega, halfDiff_bias_eq he p r k m]
  obtain ⟨h1, h2⟩ := jensen_of_nine h9 hq kill he p r f g hf hg ha₁ ha₂ hp hr hk hk'
  exact ⟨signed_bias_real he p r k m, h1, h2⟩

/-- Claim `lengthad`, from `least_even_length`: the least admissible even length is the one
given there, and it is at most `3 q^C₀ / α ≤ √(n/h)/4`. -/
theorem lengthad_verified : lengthad := by
  intro q C₀ h n hq hC hh hhn α ha t ht hlo hleast
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨t₀, ht₀, hlo₀, hleast₀, hbound⟩ := least_even_length hq' hC hh hhn ha
  obtain rfl : t = t₀ := le_antisymm (hleast t₀ ht₀ hlo₀) (hleast₀ t ht hlo)
  have hh0 : 0 < h := by linarith
  have hn0 : 0 < n := by linarith
  have hr : 0 < Real.sqrt (h / n) := Real.sqrt_pos.2 (div_pos hh0 hn0)
  have hα0 : 0 < α := mul_pos (Real.rpow_pos_of_pos hq0 _) hr
  have hu1 : 1 ≤ (q : ℝ) ^ C₀ / α := by
    rw [le_div_iff₀ hα0, one_mul]
    exact ha.le.trans (Real.one_le_rpow (by linarith) hC)
  have ht3 : (t : ℝ) ≤ 3 * ((q : ℝ) ^ C₀ / α) := by
    have hc := hleast (2 * ⌈(q : ℝ) ^ C₀ / α / 2⌉₊) (even_two_mul _) (by
      push_cast
      linarith [Nat.le_ceil ((q : ℝ) ^ C₀ / α / 2)])
    have hcl := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) ^ C₀ / α / 2 by linarith)
    have hc' : (t : ℝ) ≤ 2 * (⌈(q : ℝ) ^ C₀ / α / 2⌉₊ : ℝ) := by exact_mod_cast hc
    linarith
  have hur : (q : ℝ) ^ C₀ / α * Real.sqrt (h / n) = 1 / (q : ℝ) ^ 4 := by
    change (q : ℝ) ^ C₀ / ((q : ℝ) ^ (C₀ + 4) * Real.sqrt (h / n)) * Real.sqrt (h / n) = _
    rw [Real.rpow_add hq0, show (q : ℝ) ^ (4 : ℝ) = (q : ℝ) ^ (4 : ℕ) by norm_cast]
    have hpos := Real.rpow_pos_of_pos hq0 C₀
    field_simp
  have hq4 : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq' 4
  have htr : (t : ℝ) * Real.sqrt (h / n) ≤ 1 / 4 := by
    calc (t : ℝ) * Real.sqrt (h / n) ≤ 3 * ((q : ℝ) ^ C₀ / α) * Real.sqrt (h / n) :=
          mul_le_mul_of_nonneg_right ht3 hr.le
      _ = 3 / (q : ℝ) ^ 4 := by rw [mul_assoc, hur]; ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsq : Real.sqrt (n / h) = (Real.sqrt (h / n))⁻¹ := by rw [← inv_div, Real.sqrt_inv]
  refine ⟨by rw [mul_div_assoc]; exact ht3, ?_, hbound⟩
  rw [hsq, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← one_div, le_div_iff₀ hr]
  linarith

/-- Claim `descent`. One step is assembled from `biased_pieces`, `quotient_bias`, `slope_image`
and `shrink_of_nine`, and the cost is `large_of_spread`, all with the exponent of `nine_holds`. -/
theorem descent_verified : descent := by
  obtain ⟨C₀, hC₀, h9⟩ := nine_holds
  have hC0 : 0 ≤ C₀ := by linarith
  refine ⟨C₀, hC0, C₀ + 11, by linarith, fun q hq G D _ _ _ _ kill e he p r f g h hf hg hh hb =>
    ?_⟩
  intro n α
  refine ⟨fun hn ha => ?_,
    large_of_spread hq hC0 (spreadAt_of_nine h9 hq) G D kill e he p r f g h hf hg hh hb⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hα0 : 0 ≤ α := mul_nonneg (Real.rpow_nonneg hq0.le _) (Real.sqrt_nonneg _)
  let δ := (2 : ℝ) ^ (-(h + 2))
  let F := fun z w => f z * g w * e z w
  have hF : ∀ z w, ‖F z w‖ ≤ 1 := by
    intro z w
    rw [show F z w = _ from rfl, norm_mul, norm_mul, he.norm_eq, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg w)).trans (hf z)
  have h4 : 4 * δ ≤ ‖∑ z, ∑ w, (p.mass z : ℂ) * r.mass w * F z w‖ := by
    have h4' : 4 * δ = (2 : ℝ) ^ (-h) := by
      unfold δ
      rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg two_pos.le 2, Real.rpow_two]
      ring
    rw [h4']
    simpa only [F, mul_assoc] using hb
  obtain ⟨H, K, x, y, u, v, hu, hv, hpu, hrv, hpiece⟩ :=
    biased_pieces p r F hF α (by unfold δ; positivity) h4
  let S := (he.annLeft K).addSubgroupOf H
  let T := (he.annRight H).addSubgroupOf K
  let π := QuotientAddGroup.mk' S
  let ρ := QuotientAddGroup.mk' T
  obtain ⟨f', g', hf', hg', heq⟩ := quotient_bias he H K x y u v f g hf hg
  have hpu' : ∀ z : H, (2 : ℝ) ^ (-(h + 3 + α * n)) * u.mass z ≤ p.mass (x + z) := fun z =>
    (mul_le_mul_of_nonneg_right (piece_bound H hα0 le_rfl) (u.nonneg z)).trans (hpu z)
  have hrv' : ∀ w : K, (2 : ℝ) ^ (-(h + 3 + α * n)) * v.mass w ≤ r.mass (y + w) := fun w =>
    (mul_le_mul_of_nonneg_right (piece_bound K hα0 (by rw [← he.card_eq])) (v.nonneg w)).trans
      (hrv w)
  have hmp : (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass p H x := by
    rw [cosetMass_translate]
    calc (2 : ℝ) ^ (-(h + 3 + α * n)) = ∑ z : H, (2 : ℝ) ^ (-(h + 3 + α * n)) * u.mass z := by
          rw [← Finset.mul_sum, u.total, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hpu' z
  have hmr : (2 : ℝ) ^ (-(h + 3 + α * n)) ≤ cosetMass r K y := by
    rw [cosetMass_translate]
    calc (2 : ℝ) ^ (-(h + 3 + α * n)) = ∑ w : K, (2 : ℝ) ^ (-(h + 3 + α * n)) * v.mass w := by
          rw [← Finset.mul_sum, v.total, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun w _ => hrv' w
  have hbias : (2 : ℝ) ^ (-(h + 1)) ≤ ‖∑ z : H, ∑ w : K, (u.mass z : ℂ) * v.mass w *
      f (x + z) * g (y + w) * e (x + z) (y + w)‖ := by
    have h2δ : (2 : ℝ) ^ (-(h + 1)) = 2 * δ := by
      unfold δ
      rw [show -(h + 1) = -(h + 2) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      ring
    rw [h2δ]
    simpa only [F, mul_assoc] using hpiece
  have heq' : ∑ a, ∑ b, ((imageLaw u π).mass a : ℂ) * (imageLaw v ρ).mass b * f' a * g' b *
      he.quotPairing H K a b = ∑ z : H, ∑ w : K, (u.mass z : ℂ) * v.mass w *
        f (x + z) * g (y + w) * e (x + z) (y + w) :=
    heq.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring)
  have hkill : ∀ z : ↥H ⧸ S, q • z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective S z
    rw [← map_nsmul, show q • w = 0 from Subtype.ext (kill w), map_zero]
  have hp' := slope_image hu π (QuotientAddGroup.mk'_surjective S)
  have hr' := slope_image hv ρ (QuotientAddGroup.mk'_surjective T)
  have hE := he.quotPairing_perfect H K
  have hdrop := shrink_of_nine h9 hC0 hq hh hn ha hkill hE _ _ f' g' hf' hg' hp' hr'
    (by rw [heq']; exact hbias)
  refine ⟨H, K, x, y, u, v, hmp, hmr, hpu', hrv', hu, hv, hbias, ↥H ⧸ S, ↥K ⧸ T,
    inferInstance, inferInstance, inferInstance, inferInstance, π, ρ, he.quotPairing H K,
    imageLaw u π, imageLaw v ρ, f', g', QuotientAddGroup.mk'_surjective S,
    QuotientAddGroup.mk'_surjective T, fun z => ?_, fun w => ?_,
    fun z w => he.quotPairing_mk H K z w, hE, fun _ => rfl, fun _ => rfl, hp', hr', hf', hg',
    heq', hdrop⟩
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      he.mem_annLeft]
    exact ⟨fun hz w => hz w w.2, fun hz w hw => hz ⟨w, hw⟩⟩
  · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      he.mem_annRight]
    exact ⟨fun hw z => hw z z.2, fun hw z hz => hw ⟨z, hz⟩⟩

/-- Claim `near-unit`, from `duality_holds` with unit weights, and `unit_mean` for the equality
case `h = 0`. -/
theorem nearUnit_verified : nearUnit := by
  obtain ⟨C, hC, hd⟩ := duality_holds
  refine ⟨C, hC, fun q hq G D _ _ _ _ kill e he p r h => ?_⟩
  intro n h0 _ hn hb
  refine ⟨fun hz => ?_, hd q hq G D kill e he p r (fun _ => 1) (fun _ => 1) h
    (fun _ => by simp) (fun _ => by simp) h0 hn (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    (by simpa only [mul_one] using hb)⟩
  subst hz
  have hb1 : 1 ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * e x y‖ := by
    simpa only [neg_zero, Real.rpow_zero] using hb
  let w : G × D → ℝ := fun xy => p.mass xy.1 * r.mass xy.2
  let u : G × D → ℂ := fun xy => e xy.1 xy.2
  have ht : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, r.total, mul_one, p.total]
  have hw : 1 ≤ ‖∑ i, (w i : ℂ) * u i‖ := by
    simpa only [Fintype.sum_prod_type, w, u, Complex.ofReal_mul] using hb1
  have hmean := unit_mean w (fun i => mul_nonneg (p.nonneg i.1) (r.nonneg i.2)) ht u
    (fun i => he.norm_eq _ _) hw
  intro x x' y y' hx hx' hy hy'
  exact (hmean (x, y) (mul_pos hx hy)).trans (hmean (x', y') (mul_pos hx' hy')).symm

/-- Claim `weighted-small`, from `weighted_small` with the exponent of `large_of_spread`. -/
theorem weightedSmall_verified : weightedSmall := by
  obtain ⟨C₀, hC₀, h9⟩ := nine_holds
  refine ⟨C₀ + 11, by linarith, fun q hq G D _ _ _ _ kill e he p r f g h => ?_⟩
  intro L hf hg hb
  have hl := large_of_spread hq (by linarith) (spreadAt_of_nine h9 hq)
  exact ⟨fun hh => hl G D kill e he p r f g h hf hg hh hb,
    fun hh _ => weighted_small hq hl kill he p r f g hf hg hh hb⟩

end ApproximateDuality.Pairing
