module

public import OAITensorPrice

import OAITensorPriceBasic
import WiresAssembled

/-! # Geometric obstructions to discounted wire expansions -/

public section

open OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge

/-- A fixed price saving is impossible with arbitrarily small alphabet entropy
and arbitrarily steep decay above the discounted price. -/
theorem no_discount (W : Wires Plane) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ K₀ η : ℝ, 0 < K₀ → 0 < η →
      ∃ (K : ℝ) (_ : K₀ ≤ K) (H I : Type) (_ : Fintype H) (_ : Nonempty H)
        (_ : Fintype I) (_ : Nonempty I)
        (z : I → (H → W.Index) → ℂ) (price : I → ℝ),
        bits I ≤ η * (Fintype.card H : ℝ) ∧
        (∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)) ∧
        (∀ x, ∑ i, z i x = ∏ j, W.tensor ℂ (x j)) ∧
        (∀ i x, ‖z i x‖ ≤ (2 : ℝ) ^ (K * (((W.cost - 2 * δ) * Fintype.card H) - price i)))) :
    False := by
  classical
  refine BlockObstruction.assembled.forbid W δ hd ?_
  intro p η hη
  let K₀ : ℝ := (p + η) / δ + 1
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  obtain ⟨K, hK, H, I, finH, nonemptyH, finI, nonemptyI, z, price,
    hbits, htp, hexact, hnorm⟩ := h K₀ η hK₀ hη
  have hKpos : 0 < K := hK₀.trans_le hK
  have hKδ : (p : ℝ) + η ≤ K * δ :=
    (div_le_iff₀ hd).mp ((le_add_of_nonneg_right zero_le_one).trans hK)
  have hcard : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H) :=
    (bits_le_iff I _).mp hbits
  refine ⟨{
    H := H
    finH := finH
    nonemptyH := nonemptyH
    I := I
    finI := finI
    nonemptyI := nonemptyI
    card_le := hcard
    z := z
    price := price
    tp := htp
    expansion := ?_
  }⟩
  intro k
  let keep (f : Fin k → I) : Prop :=
    ∑ j, price (f j) ≤ (W.cost - δ) * k * Fintype.card H
  let tail := Finset.univ.filter fun f => ¬ keep f
  refine ⟨Finset.univ.filter keep, fun f hf => (Finset.mem_filter.mp hf).2, ?_⟩
  intro x
  let word (f : Fin k → I) : ℂ := ∏ j, z (f j) (x j)
  have hexpand : (∏ j, ∏ a, W.tensor ℂ (x j a)) = ∑ f, word f := by
    simp_rw [← hexact]
    exact Fintype.prod_sum (fun j i => z i (x j))
  have hsplit : (∑ f, word f) =
      (∑ f ∈ Finset.univ.filter keep, word f) + ∑ f ∈ tail, word f :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ keep word).symm
  have hword (f : Fin k → I) (hf : f ∈ tail) :
      ‖word f‖ ≤ (2 : ℝ) ^ (-(p + η) * k * Fintype.card H) := by
    have hprice : (W.cost - δ) * (k : ℝ) * Fintype.card H ≤ ∑ j, price (f j) :=
      le_of_not_ge (Finset.mem_filter.mp hf).2
    dsimp only [word]
    rw [Complex.norm_prod]
    calc
      _ ≤ ∏ j : Fin k, (2 : ℝ) ^
          (K * (((W.cost - 2 * δ) * Fintype.card H) - price (f j))) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hnorm (f j) (x j))
      _ = (2 : ℝ) ^ (K * ((k : ℝ) * ((W.cost - 2 * δ) * Fintype.card H) -
          ∑ j, price (f j))) := by
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hgap : (k : ℝ) * ((W.cost - 2 * δ) * Fintype.card H) -
            ∑ j, price (f j) ≤ -(δ * k * Fintype.card H) := by
          linarith only [hprice]
        calc
          _ ≤ K * -(δ * k * Fintype.card H) := mul_le_mul_of_nonneg_left hgap hKpos.le
          _ = -(K * δ) * k * Fintype.card H := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_neg hKδ) (Nat.cast_nonneg k))
            (Nat.cast_nonneg (Fintype.card H))
  have hcount : (Fintype.card (Fin k → I) : ℝ) ≤
      (2 : ℝ) ^ (η * Fintype.card H * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k
  refine ⟨0, ?_⟩
  simp only [Int.cast_zero, mul_zero, sub_zero]
  change ‖(∏ j, ∏ a, W.tensor ℂ (x j a)) -
    (∑ f ∈ Finset.univ.filter keep, word f)‖ ≤
    ((2 : ℝ) ^ (p * k * Fintype.card H : ℕ))⁻¹
  rw [hexpand, hsplit, add_sub_cancel_left, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_mul,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖∑ f ∈ tail, word f‖ ≤ ∑ f ∈ tail, ‖word f‖ := norm_sum_le _ _
    _ ≤ (tail.card : ℝ) * (2 : ℝ) ^ (-(p + η) * k * Fintype.card H) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (fun f hf => hword f hf))
    _ ≤ (2 : ℝ) ^ (η * Fintype.card H * k) *
        (2 : ℝ) ^ (-(p + η) * k * Fintype.card H) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_univ tail)).trans hcount) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- With at most `R ^ 2` bits of index entropy, a uniform saving cannot hold for all
large `R` and all `m ≥ R`, even with a surcharge of `C * m / R` per exceptional cell
when each such cell lowers the exponent in the entry bound by `A * m`. -/
theorem no_grid_discount (W : Wires Plane) (C : ℝ) {A g : ℝ}
    (hA : 0 < A) (hg : 0 < g)
    (h : ∃ R₀ : ℕ, ∀ R m : ℕ, R₀ ≤ R → R ≤ m →
      ∃ (H I : Type) (_ : Fintype H) (_ : Nonempty H)
        (_ : Fintype I) (_ : Nonempty I)
        (z : I → (H → W.Index) → ℂ) (price : I → ℝ) (bad : I → ℕ),
        Fintype.card H = R * m ∧
        bits I ≤ (R : ℝ) ^ 2 ∧
        (∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)) ∧
        (∀ x, ∑ i, z i x = ∏ j, W.tensor ℂ (x j)) ∧
        (∀ i, price i ≤ (W.cost - g) * R * m + C * m / R * bad i) ∧
        (∀ i x, ‖z i x‖ ≤ (2 : ℝ) ^ (C * R * m - A * m * bad i))) :
    False := by
  refine no_discount W (δ := g / 4) (by positivity) ?_
  intro K₀ η hK₀ hη
  obtain ⟨R₀, hgrid⟩ := h
  let K := max K₀ (2 * C / g)
  have hK : K₀ ≤ K := le_max_left _ _
  have hCK : C ≤ K * (g / 2) := by
    have hbound : 2 * C ≤ K * g := (div_le_iff₀ hg).mp (le_max_right _ _)
    linarith only [hbound]
  obtain ⟨r, hr⟩ := exists_nat_ge (C * K / A)
  let R := max (max R₀ 1) r
  have hR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans (le_max_left _ r)
  have hRpos : (0 : ℝ) < R := by
    have hRone : 1 ≤ R := (le_max_right R₀ 1).trans (le_max_left _ r)
    exact_mod_cast (show 0 < R from hRone)
  have hrR : (C * K / A) ≤ (R : ℝ) :=
    hr.trans (Nat.cast_le.mpr (le_max_right (max R₀ 1) r))
  have hRate : K * C / (R : ℝ) ≤ A := by
    rw [mul_comm K C]
    exact (div_le_iff₀ hRpos).mpr (((div_le_iff₀ hA).mp hrR).trans_eq (mul_comm _ _))
  obtain ⟨n, hn⟩ := exists_nat_ge ((R : ℝ) / η)
  let m := max R n
  have hRm : R ≤ m := le_max_left _ _
  have hRmη : (R : ℝ) ≤ η * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (hn.trans (Nat.cast_le.mpr (le_max_right R n)))
  obtain ⟨H, I, finH, nonemptyH, finI, nonemptyI, z, price, bad, hH, hbits, htp,
    hexact, hprice, hnorm⟩ := hgrid R m hR₀ hRm
  refine ⟨K, hK, H, I, finH, nonemptyH, finI, nonemptyI, z, price, ?_, htp, hexact, ?_⟩
  · calc
      bits I ≤ (R : ℝ) ^ 2 := hbits
      _ ≤ (R : ℝ) * (η * m) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hRmη hRpos.le
      _ = η * (Fintype.card H : ℝ) := by rw [hH, Nat.cast_mul]; ring
  · intro i x
    refine (hnorm i x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    calc
      C * R * m - A * m * bad i ≤ (K * (g / 2)) * R * m - (K * C / R) * m * bad i :=
        sub_le_sub
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hRpos.le)
            (Nat.cast_nonneg m))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg m))
            (Nat.cast_nonneg (bad i)))
      _ = K * ((g / 2) * (R : ℝ) * m - C * m / R * bad i) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hK₀.trans_le hK).le
        rw [hH, Nat.cast_mul]
        linarith only [hprice i]

end WalshRank.Bridge
