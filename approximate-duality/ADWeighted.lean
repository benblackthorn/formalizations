module

public import ADLog
public import ADGrowth
public import ADDescent
public import ADProduct
public import ADPower
public import ADPhase

/-! # Weighted bias for `0 < h < 1`

Section 5.2 remarks that the argument for `0 < h < 1` up to the orthogonal pieces also works
with weights of modulus at most one, using their products on the copies, and that fixing the
two most likely phases then costs at most `2L + log q` bits on each side, with `L = q^C √(n h)`.

We take `N ≥ 1/h` independent copies with the product pairing and the product weights
`∏ᵢ f(xᵢ)` and `∏ᵢ g(yᵢ)`. The weighted bias of the copies is the `N`-th power of the weighted
bias (`bias_piLaw_weighted`), the large-bias case gives a rectangle of the copies with loss
`N L`, and the opposite filtrations of `ADPower` give orthogonal pieces with loss `L`
(`pieces_of_rectangle_pi`, `power_pieces_weighted`). On the product of the two cosets the
pairing is a row phase times a column phase, both `q`-th roots of unity, and fixing each at a
most likely value costs a factor `1/q` per side (`rectangle_of_pieces`). -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-! ### Product weights on the copies -/

/-- A product of weights of modulus at most one has modulus at most one. -/
theorem norm_prod_weight_le_one {G ι : Type} [Fintype ι] (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (x : ι → G) : ‖∏ i, f (x i)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf (x i)

/-- The weighted bias of the product laws under the product pairing and the product weights is
the `N`-th power of the weighted bias. With `f = g = 1` this is `bias_piLaw`. -/
theorem bias_piLaw_weighted {G D : Type} [Fintype G] [Fintype D] (p : Law G) (r : Law D)
    (f : G → ℂ) (g : D → ℂ) (e : G → D → ℂ) (N : ℕ) :
    ∑ x : Fin N → G, ∑ y : Fin N → D, ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y *
        (∏ i, f (x i)) * (∏ i, g (y i)) * ∏ i, e (x i) (y i) =
      (∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y) ^ N := by
  have hterm : ∀ (x : Fin N → G) (y : Fin N → D),
      ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y * (∏ i, f (x i)) * (∏ i, g (y i)) *
          ∏ i, e (x i) (y i) =
        ∏ i, ((p.mass (x i) : ℂ) * r.mass (y i) * f (x i) * g (y i) * e (x i) (y i)) := by
    intro x y
    simp only [piLaw_mass, Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  calc ∑ x : Fin N → G, ∑ y : Fin N → D,
        ∏ i, ((p.mass (x i) : ℂ) * r.mass (y i) * f (x i) * g (y i) * e (x i) (y i))
      = ∑ x : Fin N → G,
          ∏ i, ∑ b, ((p.mass (x i) : ℂ) * r.mass b * f (x i) * g b * e (x i) b) :=
        Finset.sum_congr rfl fun x _ => (Fintype.prod_sum fun i b =>
          (p.mass (x i) : ℂ) * r.mass b * f (x i) * g b * e (x i) b).symm
    _ = ∏ _i : Fin N, ∑ a, ∑ b, ((p.mass a : ℂ) * r.mass b * f a * g b * e a b) :=
        (Fintype.prod_sum fun _ a => ∑ b, (p.mass a : ℂ) * r.mass b * f a * g b * e a b).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The loss of the large-bias case on `N` copies at exponent `N h` is `N` times the loss
`q^C √(n h)` on one copy, since the copies have log order `N n`. -/
theorem loss_pi (G : Type) [Fintype G] (q : ℕ) (C h : ℝ) (N : ℕ) :
    (q : ℝ) ^ C * Real.sqrt (bits (Fintype.card (Fin N → G)) * ((N : ℝ) * h)) =
      N * ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, bits_pow,
    show (N : ℝ) * bits (Fintype.card G) * ((N : ℝ) * h) =
      (N : ℝ) ^ 2 * (bits (Fintype.card G) * h) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
  ring

/-! ### Orthogonal pieces from the copies -/

/-- **One copy from many.** For `N ≥ 1` copies, a rectangle of the product laws under the
product pairing with loss `N L` gives orthogonal pieces with loss `L`. The direction groups of
the rectangle are orthogonal, and the opposite filtrations keep one step whose product of
coset masses is at least the `N`-th root `2^{-2L}` of `2^{-2NL}`. -/
theorem pieces_of_rectangle_pi {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G]
    [AddCommGroup D] {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) {N : ℕ}
    (hN : N ≠ 0) {L : ℝ}
    (hR : rectangle (piLaw p N) (piLaw r N) (fun x y => ∏ i, e (x i) (y i)) ((N : ℝ) * L)) :
    orthogonalPieces p r e L := by
  obtain ⟨H, K, x, y, hx, hy, hconst⟩ := hR
  have hHK := (he.pi N).orthogonal_of_constant hconst
  obtain ⟨U, V, c, d, hUV, hmax⟩ := exists_max_orthogonal he p r
  have hpow := cosetMass_piLaw_mul_le_pow he p r hmax N H K hHK x y
  refine ⟨U, V, c, d, ?_, hUV⟩
  have hβ0 : 0 ≤ cosetMass p U c * cosetMass r V d :=
    mul_nonneg (cosetMass_nonneg _ _ _) (cosetMass_nonneg _ _ _)
  refine le_of_pow_le_pow_left₀ hN hβ0 (le_trans ?_ hpow)
  have h2 : ((2 : ℝ) ^ (-(2 * L))) ^ N = 2 ^ (-(N * L)) * 2 ^ (-(N * L)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul hx hy (by positivity) (cosetMass_nonneg _ _ _)

/-- **Independent powers give orthogonal pieces, with weights.** Suppose `q` kills `G` and the
large-bias case holds with exponent `C`. For every `h > 0` and weights `f, g` of modulus at most
one, a weighted bias at least `2^{-h}` yields orthogonal subgroups `H ≤ G` and `K ≤ D` with
cosets of product mass at least `2^{-2L}`, where `L = q^C √(n h)` and `n = log |G|`. Take
`N ≥ 1/h` copies with the product weights and apply the large-bias case to them. -/
theorem power_pieces_weighted {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G]
    [AddCommGroup D] {q : ℕ} {C : ℝ} (hl : largeCase q C) (kill : ∀ z : G, q • z = 0)
    {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    orthogonalPieces p r e ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) := by
  obtain ⟨N, hNh⟩ : ∃ N : ℕ, 1 ≤ (N : ℝ) * h := by
    refine ⟨⌈1 / h⌉₊, ?_⟩
    have hceil := Nat.le_ceil (1 / h)
    rwa [div_le_iff₀ hh] at hceil
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul] at hNh
    linarith
  have killN : ∀ z : Fin N → G, q • z = 0 := fun z => funext fun i => by simp [kill]
  have hbias : (2 : ℝ) ^ (-((N : ℝ) * h)) ≤
      ‖∑ x : Fin N → G, ∑ y : Fin N → D, ((piLaw p N).mass x : ℂ) * (piLaw r N).mass y *
        (∏ i, f (x i)) * (∏ i, g (y i)) * ∏ i, e (x i) (y i)‖ := by
    rw [bias_piLaw_weighted, norm_pow, show -((N : ℝ) * h) = -h * N by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hb N
  have hR := hl (Fin N → G) (Fin N → D) killN _ (he.pi N) (piLaw p N) (piLaw r N)
    (fun x => ∏ i, f (x i)) (fun y => ∏ i, g (y i)) ((N : ℝ) * h)
    (norm_prod_weight_le_one f hf) (norm_prod_weight_le_one g hg) hNh hbias
  rw [loss_pi G q C h N] at hR
  exact pieces_of_rectangle_pi he p r hN0 hR

/-! ### Fixing the two phases -/

/-- Paying `log x` more bits divides the mass bound by `x`. -/
theorem two_rpow_neg_add_bits {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (2 : ℝ) ^ (-(a + bits x)) = (2 : ℝ) ^ (-a) / x := by
  rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (bits x), rpow_bits hx,
    div_eq_mul_inv]

/-- **Fixing the two most likely phases.** If `q > 0` kills `G`, orthogonal pieces with loss
`L` give a rectangle with loss `2L + log q`. On the product of the two cosets the pairing is a
row phase times a column phase, both `q`-th roots of unity, and a most likely value of each
phase keeps at least a `1/q` share of the coset mass `2^{-2L}` on its side. -/
theorem rectangle_of_pieces {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G]
    [AddCommGroup D] {q : ℕ} (hq : 0 < q) (kill : ∀ z : G, q • z = 0) {e : G → D → ℂ}
    (he : perfect e) (p : Law G) (r : Law D) {L : ℝ} (ho : orthogonalPieces p r e L) :
    rectangle p r e (2 * L + bits q) := by
  obtain ⟨H, K, x, y, hmass, horth⟩ := ho
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hA : (2 : ℝ) ^ (-(2 * L)) ≤ cosetMass p H x :=
    hmass.trans (mul_le_of_le_one_right (cosetMass_nonneg p H x) (cosetMass_le_one r K y))
  have hB : (2 : ℝ) ^ (-(2 * L)) ≤ cosetMass r K y :=
    hmass.trans (mul_le_of_le_one_left (cosetMass_nonneg r K y) (cosetMass_le_one p H x))
  have hroot := he.pow_eq_one kill
  have hx0 : x - x ∈ H := by
    rw [sub_self]
    exact H.zero_mem
  have hy0 : y - y ∈ K := by
    rw [sub_self]
    exact K.zero_mem
  obtain ⟨c₁, hc₁⟩ := exists_root_fibre hq p.mass p.nonneg (fun z => z - x ∈ H)
    (fun z => e z y) fun z => hroot z y
  obtain ⟨c₂, hc₂⟩ := exists_root_fibre hq r.mass r.nonneg (fun w => w - y ∈ K)
    (fun w => e x w) fun w => hroot x w
  have hloss := two_rpow_neg_add_bits hq0 (2 * L)
  refine rectangle_of_fibres he p r horth hx0 hy0 (c₁ := c₁) (c₂ := c₂) ?_ ?_
  · calc (2 : ℝ) ^ (-(2 * L + bits q)) = (2 : ℝ) ^ (-(2 * L)) / q := hloss
      _ ≤ cosetMass p H x / q := div_le_div_of_nonneg_right hA hq0.le
      _ ≤ _ := hc₁
  · calc (2 : ℝ) ^ (-(2 * L + bits q)) = (2 : ℝ) ^ (-(2 * L)) / q := hloss
      _ ≤ cosetMass r K y / q := div_le_div_of_nonneg_right hB hq0.le
      _ ≤ _ := hc₂

/-! ### The weighted small case -/

/-- **Weighted bias, every `h > 0`.** Suppose `q > 0` kills `G` and the large-bias case holds
with exponent `C`. For weights of modulus at most one and `h > 0`, a weighted bias at least
`2^{-h}` gives a rectangle with loss `2L + log q` on each side, where `L = q^C √(n h)` and
`n = log |G|`. -/
theorem rectangle_weighted_pos {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G]
    [AddCommGroup D] {q : ℕ} {C : ℝ} (hq : 0 < q) (hl : largeCase q C)
    (kill : ∀ z : G, q • z = 0) {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D)
    (f : G → ℂ) (g : D → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    rectangle p r e (2 * ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) + bits q) :=
  rectangle_of_pieces hq kill he p r (power_pieces_weighted hl kill he p r f g hf hg hh hb)

/-- **The weighted small case** (Section 5.2, the remark after the orthogonal pieces). Let
`q ≥ 2` kill `G`, let the large-bias case hold with exponent `C` and put `L = q^C √(n h)` with
`n = log |G|`. For `0 < h` and separate complex weights of modulus at most one, a weighted
bias at least `2^{-h}` gives a rectangle with loss `2L + log q` on each side. This includes
the printed range `0 < h < 1`. -/
theorem weighted_small {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {q : ℕ} {C : ℝ} (hq : 2 ≤ q) (hl : largeCase q C) (kill : ∀ z : G, q • z = 0)
    {e : G → D → ℂ} (he : perfect e) (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) {h : ℝ} (hh : 0 < h)
    (hb : (2 : ℝ) ^ (-h) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    rectangle p r e (2 * ((q : ℝ) ^ C * Real.sqrt (bits (Fintype.card G) * h)) + bits q) :=
  rectangle_weighted_pos (by omega) hl kill he p r f g hf hg hh hb

/-- The coarse case of the unweighted phase fixing as a loss comparison: for `q ≥ 2` and
`L ≥ 1/4` the weighted loss `2L + log q` is at most `q^6 L`. -/
theorem coarse_loss_le {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 / 4 ≤ L) :
    2 * L + bits q ≤ (q : ℝ) ^ 6 * L := by
  have h := two_rpow_neg_coarse hq hL
  rw [← two_rpow_neg_add_bits (by exact_mod_cast (show 0 < q by omega)),
    Real.rpow_le_rpow_left_iff one_lt_two] at h
  linarith

end ApproximateDuality
