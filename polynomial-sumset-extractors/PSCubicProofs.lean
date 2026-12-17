module

public import PolynomialSums
public import ApproximateDuality
import ADImage
import PSCubicProofsFeatures
import PSRare

/-! Weighted bias of a cubic with a low-rank correction from binary approximate duality. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

open ApproximateDuality hiding Law

variable {n m k l b h C : ℕ}

private def Law.toDuality (p : Law n) : ApproximateDuality.Law (V n) :=
  ⟨p.mass, p.nonneg, p.total⟩

private theorem loss_bound {A : ℝ} (hC : 4 * ((2 : ℝ) ^ A) ^ 2 ≤ C)
    (hm : m ≤ 4 * n) (hscale : C * n * b ≤ (k - l) ^ 2) (hlk : l ≤ k) :
    (2 : ℝ) ^ A * Real.sqrt (m * (b : ℝ)) + l ≤ k := by
  rw [← le_sub_iff_add_le, ← Nat.cast_sub hlk]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((2 : ℝ) ^ A) ^ 2 * (4 * n * b) := by gcongr; exact_mod_cast hm
    _ = 4 * ((2 : ℝ) ^ A) ^ 2 * n * b := by ring
    _ ≤ (C : ℝ) * n * b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) (Nat.cast_nonneg b)
    _ ≤ _ := by exact_mod_cast hscale

private theorem preimage_card (p : Law n) (hp : p.MinEntropyAtLeast k)
    (φ : V n → V m) (H : AddSubgroup (V m)) (z : V m) {loss : ℝ}
    (hloss : loss + l ≤ k)
    (hmass : (2 : ℝ) ^ (-loss) ≤ cosetMass (imageLaw p.toDuality φ) H z) :
    2 ^ l ≤ (Finset.univ.filter fun x => φ x - z ∈ H).card := by
  let S := Finset.univ.filter fun x => φ x - z ∈ H
  rw [cosetMass_imageLaw, ← Finset.sum_filter] at hmass
  have h : (2 : ℝ) ^ l ≤ S.card := by
    calc
      (2 : ℝ) ^ l = (2 : ℝ) ^ (l : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (-loss + (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = (2 : ℝ) ^ (-loss) * (2 : ℝ) ^ k := by
        rw [Real.rpow_add two_pos, Real.rpow_natCast]
      _ ≤ (∑ x ∈ S, p.mass x) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ ∑ _ ∈ S, (1 : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ => hp x
      _ = _ := by simp
  exact_mod_cast h

private theorem split_of_rectangle (p q : Law n) (hp : p.MinEntropyAtLeast k)
    (hq : q.MinEntropyAtLeast k) (g : V n → V n → F) (L : V n →ₗ[F] V n →ₗ[F] F)
    (r s : V n → F) (φ ψ : V n → V m)
    (he : ∀ x y, g x y + L x y = r x + s y + φ x ⬝ᵥ ψ y)
    {loss : ℝ} (hloss : loss + l ≤ k)
    (hrect : rectangle (imageLaw p.toDuality φ) (imageLaw q.toDuality ψ)
      (signPairing m) loss) :
    Splits l g := by
  obtain ⟨H, K, z, w, hz, hw, hconst⟩ := (rectangle_signPairing_iff _ _ _).mp hrect
  refine ⟨_, _, L, fun x => r x + dot z w, s, preimage_card p hp φ H z hloss hz,
    preimage_card q hq ψ K w hloss hw, ?_⟩
  intro x hx y hy
  have hd : φ x ⬝ᵥ ψ y = dot z w :=
    hconst _ _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  dsimp only
  rw [eq_sub_of_add_eq (he x y), hd, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ac_rfl

private theorem cube_fiber (u : V n → V h) {S : Finset (V n)} (hS : 2 ^ (l + h) ≤ S.card) :
    ∃ a : V h, 2 ^ l ≤ (S.filter fun x => u x = a).card := by
  apply exists_large_fiber S u Fintype.card_pos
  rw [← Finset.card_univ, cube_size, ← pow_add, add_comm h l]
  exact hS

-- Fix opposite halves of the two factors so each product depends on only one input.
private theorem split_of_rank_correction {g H : V n → V n → F}
    (hrank : TableRankAtMost (h + h) H) (hs : Splits (l + h) (fun x y => g x y + H x y)) :
    Splits l g := by
  obtain ⟨U, W, hH⟩ := hrank
  obtain ⟨A, B, L, r, s, hA, hB, he⟩ := hs
  let first (a : V (h + h)) : V h := fun i => a (Fin.castAdd h i)
  let last (a : V (h + h)) : V h := fun i => a (Fin.natAdd h i)
  have hdot (a b : V (h + h)) :
      a ⬝ᵥ b = first a ⬝ᵥ first b + last a ⬝ᵥ last b :=
    Fin.sum_univ_add (fun i => a i * b i)
  obtain ⟨u, hu⟩ := cube_fiber (fun x => first (U x)) hA
  obtain ⟨w, hw⟩ := cube_fiber (fun y => last (W y)) hB
  refine ⟨_, _, L, fun x => r x + last (U x) ⬝ᵥ w, fun y => s y + u ⬝ᵥ first (W y),
    hu, hw, ?_⟩
  intro x hx y hy
  obtain ⟨hxA, hux⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyB, hwy⟩ := Finset.mem_filter.mp hy
  dsimp only
  rw [eq_sub_of_add_eq (he x hxA y hyB), sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
    hH, hdot, hux, hwy]
  ac_rfl

private theorem corrected_features (f : Coeff n 3) (L : V n →ₗ[F] V n →ₗ[F] F)
    {H : V n → V n → F} (hrank : TableRankAtMost m H) :
    ∃ (r s : V n → F) (φ ψ : V n → V (n + n + m)), ∀ x y,
      eval f (x + y) + H x y + L x y = r x + s y + φ x ⬝ᵥ ψ y := by
  obtain ⟨U, W, hH⟩ := hrank
  obtain ⟨r, s, φ, ψ, he⟩ := cubic_features f L
  refine ⟨r, s, fun x => Fin.append (φ x) (U x), fun y => Fin.append (ψ y) (W y), ?_⟩
  intro x y
  rw [add_right_comm, he, hH, add_assoc (r x + s y)]
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private def modulate (u : V n → ℂ) (r : V n → F) (x : V n) : ℂ :=
  u x * binarySign (r x)

private theorem modulate_bound {u : V n → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (r : V n → F) (x : V n) : ‖modulate u r x‖ ≤ 1 := by
  rw [modulate, norm_mul, norm_binarySign, mul_one]
  exact hu x

private theorem bias_modulate (p q : Law n) (u v : V n → ℂ) (phase : V n → V n → F)
    (r s : V n → F) (φ ψ : V n → V m)
    (he : ∀ x y, phase x y = r x + s y + φ x ⬝ᵥ ψ y) :
    weightedBias p q u v phase =
      ‖∑ x, ∑ y, (p.mass x : ℂ) * q.mass y * modulate u r x * modulate v s y *
        signPairing m (φ x) (ψ y)‖ := by
  have hsign (a : F) : (bitSign a : ℂ) = binarySign a := (binarySign_eq_ofReal a).symm
  unfold weightedBias
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [hsign, he, binarySign_add, modulate, signPairing, dot, dotProduct]
  ac_rfl

/-- If the corrected cubic itself resists splitting at level `l`, the bias estimate
uses the full gap `k - l`. The rank only affects the dimension of the pairing. -/
theorem corrected_bias_of_duality (h : ApproximateDuality.duality) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n k l b d : ℕ), 1 ≤ n → l ≤ k → k ≤ n → 1 ≤ b →
      d ≤ 2 * n → C * n * b ≤ (k - l) ^ 2 →
      ∀ (f : Coeff n 3) (H : V n → V n → F), TableRankAtMost d H →
      ¬ Splits l (fun x y => eval f (x + y) + H x y) →
      ∀ p q : Law n, p.MinEntropyAtLeast k → q.MinEntropyAtLeast k →
      ∀ u v : V n → ℂ, (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
      ∀ L : V n →ₗ[F] V n →ₗ[F] F,
        weightedBias p q u v (fun x y => eval f (x + y) + H x y + L x y) < 1 / (2 : ℝ) ^ b := by
  obtain ⟨A, _, hdual⟩ := h
  obtain ⟨C, hC⟩ := exists_nat_gt (4 * ((2 : ℝ) ^ A) ^ 2)
  have hpos : 0 < C := by
    have h : (0 : ℝ) < C := lt_trans (by positivity) hC
    exact_mod_cast h
  refine ⟨C, hpos, ?_⟩
  intro n k l b d hn hlk hkn hb hd hscale f H hrank hns p q hp hq u v hu hv L
  obtain ⟨r, s, φ, ψ, he⟩ := corrected_features f L hrank
  have hbn : b ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * b ≤ C * n * b := Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left n hpos)
      _ ≤ (k - l) ^ 2 := hscale
      _ ≤ n ^ 2 := Nat.pow_le_pow_left ((Nat.sub_le k l).trans hkn) 2
      _ = n * n := sq n
  have hlow : (1 : ℝ) ≤ b := by exact_mod_cast hb
  let m := n + n + d
  have hm : m ≤ 4 * n := by omega
  have hhigh : (b : ℝ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
  have hbinary := hdual 2 le_rfl (V m) (V m) two_nsmul_binary
    (signPairing m) (perfect_signPairing m)
    (imageLaw p.toDuality φ) (imageLaw q.toDuality ψ)
    (pushWeight p.toDuality φ (modulate u r)) (pushWeight q.toDuality ψ (modulate v s)) b
  dsimp only at hbinary
  rw [bits_card_binary, Nat.cast_ofNat] at hbinary
  by_contra! hlarge
  apply hns
  apply split_of_rectangle p q hp hq _ L r s φ ψ he (loss_bound hC.le hm hscale hlk)
  apply hbinary (norm_pushWeight_le _ _ _ (modulate_bound hu r))
    (norm_pushWeight_le _ _ _ (modulate_bound hv s)) (zero_le_one.trans hlow) hhigh
    (fun h => (not_lt_of_ge hlow h).elim)
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, ← one_div, bias_push]
  rw [bias_modulate p q u v _ r s φ ψ he] at hlarge
  exact hlarge

/-- For a cubic with no split at level `l`, a rank-`2h` correction costs `h` bits of the
entropy gap. With `l, b ≥ 1` and `l + h ≤ k ≤ n`, the weighted bias is below `2⁻ᵇ`
when `C n b ≤ (k - h - l)²`. -/
theorem cubic_bias_of_duality (h : ApproximateDuality.duality) : CubicBias := by
  obtain ⟨C, hC, bound⟩ := corrected_bias_of_duality h
  refine ⟨C, hC, ?_⟩
  intro n k l b d hn _ hlk hkn hb hscale f hns p q hp hq u v hu hv H hrank L
  rw [Nat.sub_sub, Nat.add_comm d l] at hscale
  exact bound n k (l + d) b (d + d) hn hlk hkn hb (by omega) hscale f H hrank
    (fun hs => hns (split_of_rank_correction hrank hs)) p q hp hq u v hu hv L

end PolynomialSums
