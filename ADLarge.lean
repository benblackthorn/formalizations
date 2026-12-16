module

public import ADPiece
public import ADReduce
public import ADPullback

/-! Large-bias-parameter case of the duality estimate, given the entropy bound
for laws with slope. A potential with h + 1 absorbs the sum of all descent costs. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- Multiplying the slope factor by the log size gives the square-root loss. -/
theorem sqrt_div_mul_self {n h : ℝ} (hn : 0 < n) :
    Real.sqrt (h / n) * n = Real.sqrt (n * h) := by
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_mul hn.le, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.2 hn).ne']
  rw [mul_comm (Real.sqrt n), mul_assoc, Real.mul_self_sqrt hn.le]

/-- One eighth of the new bound pays for both the selected piece and a phase. -/
private theorem pay_step {q : ℕ} {A h n m : ℝ} (hq : 2 ≤ q) (hA : 0 ≤ A)
    (hh : 1 ≤ h) (hn : h ≤ n) (hm : 0 ≤ m) (hdrop : m ≤ n / 2) :
    h + 2 + (q : ℝ) ^ (A + 4) * Real.sqrt (h/n) * n +
      (q : ℝ) ^ (A + 10) * Real.sqrt (m * (h + 1 + 1)) + bits q ≤
        (q : ℝ) ^ (A + 10) * Real.sqrt (n * (h + 1)) := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hn0 : 0 < n := by linarith
  have hh0 : 0 < h := by linarith
  let s := Real.sqrt (n * (h + 1))
  have hs : h ≤ s := by
    unfold s
    rw [Real.le_sqrt hh0.le (by positivity)]
    nlinarith
  have hc : Real.sqrt (m * (h + 1 + 1)) ≤ (7/8) * s := by
    have hs' : s ^ 2 = n * (h + 1) := Real.sq_sqrt (by positivity)
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by unfold s; positivity),
      Real.sq_sqrt (by positivity), mul_pow, hs']
    nlinarith [mul_le_mul_of_nonneg_right hdrop (show 0 ≤ h + 1 + 1 by linarith)]
  let B := (q : ℝ) ^ (A + 4)
  let Q := (q : ℝ) ^ (A + 10)
  have hb : (q : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ q)
      (show 1 ≤ A + 4 by linarith)
  have hB : 0 ≤ B := by linarith
  have hQ : 64 * B ≤ Q := by
    have hp : (64 : ℝ) ≤ (q : ℝ) ^ (6 : ℝ) := by
      convert Real.rpow_le_rpow zero_le_two hq' (by norm_num : (0 : ℝ) ≤ 6) using 1
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hp hB
    unfold B at hmul
    rwa [← Real.rpow_add hq0, show (6 : ℝ) + (A + 4) = A + 10 by ring] at hmul
  have hsb : h ≤ B * s := hs.trans (le_mul_of_one_le_left (hh0.le.trans hs) (by linarith))
  have hbits : bits q ≤ B * s := (bits_natCast_le q).trans
    (hb.trans (le_mul_of_one_le_right hB (hh.trans hs)))
  have hsqrt : Real.sqrt (n * h) ≤ s :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hn0.le)
  rw [mul_assoc _ (Real.sqrt (h / n)), sqrt_div_mul_self hn0]
  change h + 2 + B * Real.sqrt (n * h) + Q * _ + bits q ≤ Q * s
  linarith [mul_le_mul_of_nonneg_left hsqrt hB, mul_le_mul_of_nonneg_left hc
    (show 0 ≤ Q by linarith), mul_le_mul_of_nonneg_right hQ (hh0.le.trans hs)]

/-- A lower bound using the ambient order pays for the actual subgroup index. -/
private theorem piece_budget {G : Type} [Fintype G] [AddCommGroup G] (H : AddSubgroup G)
    {h n a : ℝ} (ha : 0 ≤ a) (hn : bits (Fintype.card G) = n) :
    (2 : ℝ) ^ (-(h + 2 + a * n)) ≤
      (2 : ℝ) ^ (-(h + 2)) * (H.index : ℝ) ^ (-a) := by
  have hi : 0 < (H.index : ℝ) := by exact_mod_cast AddSubgroup.index_pos
  rw [neg_add, Real.rpow_add two_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : bits H.index ≤ n := by rw [bits_index, hn]; exact sub_le_self _ (logSize_nonneg H)
  conv_rhs => lhs; rw [← rpow_bits hi]
  rw [← Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- The internal induction keeps one extra bit in the bias parameter. This makes the
potential decrease by a fixed factor even at h = 1. -/
private theorem largeAux {q : ℕ} {A : ℝ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hs : spreadAt q A)
    (N : ℕ) : ∀ (G D : Type) [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D],
    Fintype.card G = N → (∀ z : G, q • z = 0) → ∀ e : G → D → ℂ, perfect e →
    ∀ (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ) (h : ℝ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 1 ≤ h →
    (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
    rectangle p r e ((q : ℝ) ^ (A + 10) * Real.sqrt (bits (Fintype.card G) * (h + 1))) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
  intro G D _ _ _ _ hcard kill e he p r f g h hf hg hh hb
  let n := bits (Fintype.card G)
  have hn0 : 0 ≤ n := bits_nonneg (by exact_mod_cast Fintype.card_pos)
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by linarith
  have hq0 : 0 < (q : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  let a := (q : ℝ) ^ (A + 4) * Real.sqrt (h/n)
  let loss := (q : ℝ) ^ (A + 10) * Real.sqrt (n * (h + 1))
  have point : n ≤ loss → rectangle p r e loss :=
    fun hl => rectangle_point p r e hl (by rw [← he.card_eq]; exact hl)
  have hr : n ≤ h → n ≤ loss := by
    intro hnh
    apply le_trans _ (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (Real.one_le_rpow hq1 (show 0 ≤ A + 10 by linarith)))
    rw [Real.le_sqrt hn0 (by positivity)]
    nlinarith
  rcases le_or_gt n h with hnh | hn
  · exact point (hr hnh)
  have hn' := hh0.trans hn
  rcases le_or_gt 1 a with ha | ha
  · apply point
    apply le_trans (le_mul_of_one_le_left hn0 ha)
    unfold a loss
    rw [mul_assoc, sqrt_div_mul_self hn']
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _) (by positivity)
  have ha0 : 0 ≤ a := by unfold a; positivity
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
  obtain ⟨H,K,x,y,u,v,hu,hv,hpu,hrv,hpiece⟩ :=
    biased_pieces p r F hF a (by unfold δ; positivity) h4
  let S := (he.annLeft K).addSubgroupOf H
  let T := (he.annRight H).addSubgroupOf K
  let π := QuotientAddGroup.mk' S
  let ρ := QuotientAddGroup.mk' T
  let E := he.quotPairing H K
  have hE : perfect E := he.quotPairing_perfect H K
  obtain ⟨f',g',hf',hg',heq⟩ := quotient_bias he H K x y u v f g hf hg
  have h2 : (2 : ℝ) ^ (-(h+1)) ≤
      ‖∑ z, ∑ w, ((imageLaw u π).mass z : ℂ) * (imageLaw v ρ).mass w * f' z * g' w * E z w‖ := by
    rw [heq]
    convert hpiece using 1
    unfold δ
    rw [show -(h+2) = -(h+1) + -1 by ring, Real.rpow_add two_pos, Real.rpow_neg two_pos.le 1,
      Real.rpow_one]
    ring
  have hkill : ∀ z : ↥H ⧸ S, q • z = 0 := by
    intro z
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective S z
    rw [← map_nsmul, show q • w = 0 from Subtype.ext (kill w), map_zero]
  have hp' := slope_image hu π (QuotientAddGroup.mk'_surjective S)
  have hr' := slope_image hv ρ (QuotientAddGroup.mk'_surjective T)
  have hdrop := shrink hq hA hs hh hn.le ha hkill hE _ _ f' g' hf' hg' hp' hr' h2
  let m := bits (Fintype.card (↥H ⧸ S))
  have hm : 0 ≤ m := bits_nonneg (by exact_mod_cast Fintype.card_pos)
  have hlt : Fintype.card (↥H ⧸ S) < N := by
    rw [← hcard]
    by_contra! h'
    have hnm : n ≤ m := bits_le_bits (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast h')
    change m ≤ n / 2 at hdrop
    linarith
  have hind := ih _ hlt _ _ rfl hkill E hE (imageLaw u π) (imageLaw v ρ) f' g' (h+1)
    hf' hg' (by linarith) h2
  have hleft : ∀ z : H, (2 : ℝ) ^ (-(h+2+a*n)) * u.mass z ≤ p.mass (x+z) :=
    fun z => (mul_le_mul_of_nonneg_right (piece_budget H ha0 rfl) (u.nonneg z)).trans (hpu z)
  have hright : ∀ w : K, (2 : ℝ) ^ (-(h+2+a*n)) * v.mass w ≤ r.mass (y+w) :=
    fun w => (mul_le_mul_of_nonneg_right (piece_budget K ha0 (congrArg
      (fun k : ℕ => bits k) he.card_eq.symm)) (v.nonneg w)).trans (hrv w)
  exact rectangle_mono (pay_step hq hA hh hn.le hm hdrop)
    (pullback_rectangle hq kill he p r H K x y u v _ _ hleft hright hind)

/-- The large-parameter bound follows uniformly from the slope estimate. -/
theorem large_of_spread {q : ℕ} {A : ℝ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hs : spreadAt q A) :
    largeCase q (A + 11) := by
  intro G D _ _ _ _ kill e he p r f g h hf hg hh hb
  refine rectangle_mono ?_ (largeAux hq hA hs _ G D rfl kill e he p r f g h hf hg hh hb)
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hn : 0 ≤ bits (Fintype.card G) := bits_nonneg (by exact_mod_cast Fintype.card_pos)
  have hh' : 0 ≤ h := by linarith
  rw [show A + 11 = (A + 10) + 1 by ring, Real.rpow_add hq0 (A + 10) 1, Real.rpow_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hn
  have h4 : 4 ≤ (q : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 hh']

end ApproximateDuality
