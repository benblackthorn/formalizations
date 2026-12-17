module

public import PSRankTransfer
public import PSEval
import PSRare

/-! Transfer of the prescribed-gradient bound to affine observations on flats. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

section Counting

variable {α ι : Type} [Fintype α] [Fintype ι] {b : ℕ}

private theorem rare_cover_pow {E : α → Prop} (P : ι → α → Prop) {t : ℕ}
    (hι : Fintype.card ι ≤ 2 ^ t) (hP : ∀ i, Rare (P i) (b + t))
    (hE : ∀ x, E x → ∃ i, P i x) : Rare E b :=
  rare_cover P hE hP (by rw [pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hι)

end Counting

section Flat

variable {n a D k b : ℕ}

private def ObservesGradient (T : Coeff n D → V n → V a) (X : V a →ₗ[F] V n) : Prop :=
  ∃ π : V n →ₗ[F] V a, Function.Bijective (fun t => π (X t)) ∧
    ∀ (P : Coeff a D) (p : Coeff n D), (∀ x, eval p x = eval P (π x)) →
      ∀ (f₀ : Coeff n D) (x : V n), T (f₀ + p) x = T f₀ x + grad P (π x)

/-- For a fixed flat and affine prescription, each background polynomial gives
one prescribed right side for the gradient in dimension `a`. -/
private theorem rare_prescription (he : EvalCompAffine)
    (hgrad : ∀ R : V a → V a, Rare (Hits (D := D) k R) b)
    (T : Coeff n D → V n → V a) (x₀ : V n) (X : V a →ₗ[F] V n)
    (hX : ObservesGradient T X) (L : V a →ₗ[F] V a) (c : V a) :
    Rare (fun f => 2 ^ k ≤ Nat.card {t : V a // T f (x₀ + X t) = L t + c}) b := by
  obtain ⟨π, hπ, hadd⟩ := hX
  choose pull hpull using fun P : Coeff a D => he P π.toAffineMap
  let e : V a ≃ V a := Equiv.ofBijective (fun t => π (x₀ + X t)) (by
    simp only [map_add]
    exact (Equiv.addLeft (π x₀)).bijective.comp hπ)
  apply rare_translate pull
  intro f₀
  let R := fun z => L (e.symm z) + c - T f₀ (x₀ + X (e.symm z))
  apply rare_of_imp (hgrad R) (le := le_rfl)
  intro P hP
  have hit : ∀ t, T (f₀ + pull P) (x₀ + X t) = L t + c → grad P (e t) = R (e t) := by
    intro t ht
    rw [hadd P (pull P) (hpull P)] at ht
    simp only [R, e.symm_apply_apply, eq_sub_iff_add_eq']
    exact ht
  exact hP.trans (Nat.card_le_card_of_injective (Subtype.map e hit)
    (Subtype.map_injective hit e.injective))

private theorem card_words (a : ℕ) : Fintype.card (V a) = 2 ^ a := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private theorem card_linear [Fintype (V a →ₗ[F] V n)] :
    Fintype.card (V a →ₗ[F] V n) = 2 ^ (a * n) := by
  let e : (V a →ₗ[F] V n) ≃ (Fin n → V a) :=
    LinearMap.toMatrix'.toEquiv.trans Matrix.of.symm
  rw [Fintype.card_congr e, Fintype.card_fun, card_words, Fintype.card_fin, Nat.pow_mul]

/-- The flat costs at most `n + a * n` bits and the affine prescription costs
`a * a + a` bits. A single suitable projection suffices for each flat. -/
private theorem rare_flat_hits (he : EvalCompAffine) (ha : 1 ≤ a) (han : a ≤ n)
    (hgrad : ∀ R : V a → V a, Rare (Hits (D := D) k R) (b + 4 * a * n))
    (T : Coeff n D → V n → V a) : Rare (FlatHits k T) b := by
  let : ∀ r, Fintype (V a →ₗ[F] V r) := fun r =>
    Fintype.ofEquiv (Matrix (Fin r) (Fin a) F) LinearMap.toMatrix'.symm.toEquiv
  let P : V n × {X // ObservesGradient T X} × (V a →ₗ[F] V a) × V a → Coeff n D → Prop
    | (x₀, X, L, c), f => 2 ^ k ≤ Nat.card {t : V a // T f (x₀ + X.val t) = L t + c}
  refine rare_cover_pow P (t := 4 * a * n) ?_ ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Fintype.card_subtype_le (ObservesGradient T)))).trans ?_
    rw [card_words, card_linear, card_linear, card_words, ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hn := Nat.le_mul_of_pos_left n ha
    have haa := Nat.mul_le_mul_left a han
    rw [Nat.mul_assoc]
    omega
  · rintro ⟨x₀, X, L, c⟩
    exact rare_prescription he hgrad T x₀ X.val X.property L c
  · rintro f ⟨x₀, X, hX, L, c, hf⟩
    exact ⟨(x₀, ⟨X, hX⟩, L, c), hf⟩

end Flat

private theorem transfer_exponent {d m A n a k r b : ℕ} (hd : 2 ≤ d)
    (ha : 1 ≤ a) (hra : r ≤ 2 * a) (hn : (m + 4 + d) * A * n ≤ k ^ d)
    (hb : 2 * ((m + 4 + d) * A) * b ≤ r * k ^ d) :
    A * (b + n + m * a * n + 4 * a * n) ≤ a * k ^ d := by
  have hbits : b + n + m * a * n + 4 * a * n ≤ (m + 4 + d) * max b (a * n) := by
    have hmax := Nat.le_max_right b (a * n)
    have hn' := (Nat.le_mul_of_pos_left n ha).trans hmax
    have hb' := Nat.le_max_left b (a * n)
    have hm := Nat.mul_le_mul_left m hmax
    have hd' := Nat.mul_le_mul_right (max b (a * n)) hd
    rw [Nat.mul_assoc m, Nat.mul_assoc 4, Nat.add_mul, Nat.add_mul]
    omega
  calc
    _ ≤ A * ((m + 4 + d) * max b (a * n)) := Nat.mul_le_mul_left _ hbits
    _ = (m + 4 + d) * A * max b (a * n) := by ac_rfl
    _ ≤ a * k ^ d := by
      rw [mul_max]
      apply max_le
      · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        rw [← Nat.mul_assoc 2 _ b, ← Nat.mul_assoc 2 a]
        exact hb.trans (Nat.mul_le_mul_right _ hra)
      · rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left a hn

/-- On flats of dimension `a` with `r ≤ 2 * a`, the prescribed-gradient estimate
gives an error exponent proportional to `r * k ^ d` for up to `2 ^ (m * a * n)`
observations per dimension. -/
theorem rank_transfer (d : ℕ) (hd : 2 ≤ d) (he : EvalCompAffine) : RankTransfer d := by
  rintro ⟨A, hA, hgrad⟩ m
  have hfactor : 0 < m + 4 + d := by omega
  refine ⟨2 * ((m + 4 + d) * A), Nat.mul_pos (by decide) (Nat.mul_pos hfactor hA), ?_⟩
  intro n k r b hk _ _ hn hb ι _ T hι E hE
  have hn' : (m + 4 + d) * A * n ≤ k ^ d := by
    rw [Nat.mul_assoc 2] at hn
    omega
  let P : {a : Set.Icc k n // r ≤ 2 * a.val} → Coeff n (d + 1) → Prop :=
    fun ⟨a, _⟩ f => ∃ i : ι a, FlatHits k (T a i) f
  refine rare_cover_pow P (t := n) ?_ ?_ ?_
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_Icc, Nat.card_Icc]
    exact (Nat.sub_le _ _).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  · rintro ⟨a, hra⟩
    obtain ⟨hka, han⟩ := a.property
    refine rare_cover_pow (fun i => FlatHits k (T a i)) (hι a hka han) ?_ (fun _ h => h)
    intro i
    refine rare_flat_hits he (hk.trans hka) han ?_ _
    apply hgrad _ _ _ hk hka
    · exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left A hfactor) han).trans hn'
    · exact transfer_exponent hd (hk.trans hka) hra hn' hb
  · intro f hf
    obtain ⟨a, hka, han, hra, hit⟩ := hE f hf
    exact ⟨⟨⟨a, hka, han⟩, hra⟩, hit⟩

/-- Taking `r = k` gives the exponent proportional to `k ^ (d + 1)` on all flats
of dimension at least `k`. -/
theorem gradient_transfer (d : ℕ) (hd : 2 ≤ d) (he : EvalCompAffine) : GradientTransfer d := by
  intro hgrad m
  obtain ⟨C, hC, bound⟩ := rank_transfer d hd he hgrad m
  refine ⟨C, hC, ?_⟩
  intro n k b hk hkn hn hb ι _ T hι E hE
  rw [Nat.pow_succ'] at hb
  apply bound n k k b hk le_rfl hkn hn hb ι T hι E
  intro f hf
  obtain ⟨a, hka, han, hit⟩ := hE f hf
  exact ⟨a, hka, han, by omega, hit⟩

end PolynomialSums
