module

public import ADResults
public import ADLift
public import ADBinary
public import ADCharacters
public import ADNoise

/-! # Integer lifts of the binary inner product

The corollary after Theorem 7.1 (claim `walsh`, `rectangle.tex`, "In particular suppose").
Let `M` be an integer matrix on the binary `n`-cube with `M x y ≡ x · y (mod 2)`. If for
independent uniform inputs `M x y = s x + t y` with probability at least `ρ`, for some integer
offsets `s, t`, the rational rank of `M` is at least `c_ρ n²`.

The parity sign `(-1)^(M x y)` is the perfect binary pairing `dotPairing 2 n`. The operator
norm bound `perfect.norm_sum_mul_le` (Lindsey's lemma) bounds every weighted bias by
`2^(-u)` with `u = (H₂(X) + H₂(Y) - n)/2`, where `H₂` is the collision entropy in bits of the
labels. For the uniform cube `H₂ = n`, so Theorem 7.1 (`integerLift_holds`) applies with
`u = n/2`; the case `n = 0` is trivial.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

/-! ## The binary parity sign -/

/-- The square root of unity `exp (πi)` is `-1`. -/
theorem unitRoot_two_one : unitRoot 2 1 = -1 := by
  have h2 : unitRoot 2 1 * unitRoot 2 1 = 1 := by
    rw [← unitRoot_add, unitRoot_eq_one_iff two_ne_zero]
    norm_num
  have h1 : unitRoot 2 1 ≠ 1 := by
    rw [Ne, unitRoot_eq_one_iff two_ne_zero]
    norm_num
  exact (mul_self_eq_one_iff.mp h2).resolve_left h1

/-- The root of unity `unitRoot 2 m` is the parity sign `(-1)^m`. -/
theorem unitRoot_two_eq (m : ℤ) : unitRoot 2 m = if m % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · rw [unitRoot_eq_one_iff two_ne_zero]
    push_cast
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = 1 + 2 * k := ⟨m / 2, by omega⟩
    rw [unitRoot_add, unitRoot_two_one,
      (unitRoot_eq_one_iff two_ne_zero (2 * k)).2 (by push_cast; omega), mul_one]

/-- The root of unity `unitRoot 2 m` only depends on the residue of `m` modulo two. -/
theorem unitRoot_two_congr {m m' : ℤ} (h : (m : ZMod 2) = m') :
    unitRoot 2 m = unitRoot 2 m' := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  push_cast at h
  rw [unitRoot_two_eq, unitRoot_two_eq, h]

/-- The integer dot product of the `0/1` representatives reduces to the binary dot product. -/
theorem intCast_sum_val_mul_val {n : ℕ} (x y : Fin n → ZMod 2) :
    ((∑ l, ((x l).val : ℤ) * (y l).val : ℤ) : ZMod 2) = dot x y := by
  simp [dot]

/-- The binary dot product pairing is `unitRoot 2` of the integer dot product of the `0/1`
representatives. -/
theorem dotPairing_two_eq {n : ℕ} (x y : Fin n → ZMod 2) :
    dotPairing 2 n x y = unitRoot 2 (∑ l, ((x l).val : ℤ) * (y l).val) := by
  have h := dotPairing_labels (I := Fin n → ZMod 2) (J := Fin n → ZMod 2) 1
    (Matrix.of fun (x : Fin n → ZMod 2) (l : Fin n) => ((x l).val : ℤ))
    (Matrix.of fun (l : Fin n) (y : Fin n → ZMod 2) => ((y l).val : ℤ))
    (fun x => x) (fun y => y) (fun x l => by simp) (fun y l => by simp) x y
  rw [h, Matrix.mul_apply]
  simp

/-- For an integer lift of the binary dot product, the parity sign `(-1)^m` is the binary
pairing `dotPairing 2 n`. -/
theorem paritySign_eq_dotPairing {n : ℕ} {m : ℤ} {x y : Fin n → ZMod 2}
    (h : (m : ZMod 2) = dot x y) :
    (if m % 2 = 0 then (1 : ℂ) else -1) = dotPairing 2 n x y := by
  rw [← unitRoot_two_eq, dotPairing_two_eq]
  exact unitRoot_two_congr (h.trans (intCast_sum_val_mul_val x y).symm)

/-! ## Lindsey's lemma for labelled inputs -/

section Lindsey

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

/-- A pushed weight of a function bounded by one is at most the pushed mass. -/
theorem norm_push_le (p : Law I) (φ : I → X) (f : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (x : X) :
    ‖∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0‖ ≤ (p.map φ).mass x := by
  refine (norm_sum_le _ _).trans ?_
  show _ ≤ ∑ i, if φ i = x then p.mass i else 0
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg i)]
    exact mul_le_of_le_one_right (p.nonneg i) (hf i)
  · simp

/-- An injective relabelling keeps the collision probability. -/
theorem sum_sq_map_of_injective (p : Law I) (φ : I → X) (hφ : Function.Injective φ) :
    ∑ x, (p.map φ).mass x ^ 2 = ∑ i, p.mass i ^ 2 := by
  have hpt : ∀ i, (p.map φ).mass (φ i) = p.mass i := by
    intro i
    show (∑ j, if φ j = φ i then p.mass j else 0) = p.mass i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hφ.ne hj]]
    simp
  calc ∑ x, (p.map φ).mass x ^ 2 =
        ∑ x, (∑ i, if φ i = x then p.mass i else 0) * (p.map φ).mass x :=
        Finset.sum_congr rfl fun x _ => sq _
    _ = ∑ i, p.mass i * (p.map φ).mass (φ i) := sum_image_mul φ p.mass _
    _ = ∑ i, p.mass i ^ 2 := by simp only [hpt, sq]

variable [AddCommGroup X] [AddCommGroup Y] {e : X → Y → ℂ}

/-- Lindsey's lemma for labelled inputs: for a perfect pairing and weights bounded by one,
the bias is at most `√|Y|` times the Euclidean norms of the laws of the two labels. -/
theorem perfect.norm_sum_labels_le (he : perfect e) (p : Law I) (r : Law J) (φ : I → X)
    (ψ : J → Y) (f : I → ℂ) (g : J → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1) :
    ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * e (φ i) (ψ j)‖ ≤
      √(Fintype.card Y) * √(∑ x, (p.map φ).mass x ^ 2) * √(∑ y, (r.map ψ).mass y ^ 2) := by
  set a : X → ℂ := fun x => ∑ i, if φ i = x then (p.mass i : ℂ) * f i else 0 with ha
  set b : Y → ℂ := fun y => ∑ j, if ψ j = y then (r.mass j : ℂ) * g j else 0 with hb
  have hsum : ∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * e (φ i) (ψ j) =
      ∑ x, ∑ y, a x * b y * e x y := by
    calc _ = ∑ i, (p.mass i : ℂ) * f i * ∑ y, b y * e (φ i) y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hb, sum_image_mul ψ (fun j => (r.mass j : ℂ) * g j) (fun y => e (φ i) y),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x, a x * ∑ y, b y * e x y :=
          (sum_image_mul φ (fun i => (p.mass i : ℂ) * f i) (fun x => ∑ y, b y * e x y)).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hsq : ∀ {K Z : Type} [Fintype K] [Fintype Z] (q : Law K) (χ : K → Z) (k : K → ℂ),
      (∀ i, ‖k i‖ ≤ 1) → ∑ z, ‖∑ i, if χ i = z then (q.mass i : ℂ) * k i else 0‖ ^ 2 ≤
        ∑ z, (q.map χ).mass z ^ 2 := fun q χ k hk =>
    Finset.sum_le_sum fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_push_le q χ k hk z) 2
  rw [hsum]
  refine (he.norm_sum_mul_le a b).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsq p φ f hf))
    (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt (hsq r ψ g hg)) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Lindsey's lemma in bits: the bias is at most `2^(-u)` with
`u = (H₂(φ X) + H₂(ψ Y) - log |Y|)/2`, where `H₂` is collision entropy. -/
theorem perfect.norm_sum_labels_le_rpow (he : perfect e) (p : Law I) (r : Law J) (φ : I → X)
    (ψ : J → Y) (f : I → ℂ) (g : J → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1) :
    ‖∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * e (φ i) (ψ j)‖ ≤
      (2 : ℝ) ^ (-((-bits (∑ x, (p.map φ).mass x ^ 2) + -bits (∑ y, (r.map ψ).mass y ^ 2) -
        bits (Fintype.card Y)) / 2)) := by
  have hY : Nonempty Y := ⟨0⟩
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hp := sum_sq_mass_pos (p.map φ)
  have hr := sum_sq_mass_pos (r.map ψ)
  have hexp : -((-bits (∑ x, (p.map φ).mass x ^ 2) + -bits (∑ y, (r.map ψ).mass y ^ 2) -
      bits (Fintype.card Y)) / 2) = bits (Fintype.card Y) / 2 +
        bits (∑ x, (p.map φ).mass x ^ 2) / 2 + bits (∑ y, (r.map ψ).mass y ^ 2) / 2 := by
    ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_add two_pos, two_rpow_bits_div_two hN,
    two_rpow_bits_div_two hp, two_rpow_bits_div_two hr]
  exact he.norm_sum_labels_le p r φ ψ f g hf hg

end Lindsey

/-! ## Uniform laws -/

/-- The uniform law on a nonempty set has collision probability `1/|S|`. -/
theorem sum_sq_uniformLaw {G : Type} [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : S.Nonempty) : ∑ x, (uniformLaw S hS).mass x ^ 2 = (S.card : ℝ)⁻¹ := by
  have h : ∀ x, (uniformLaw S hS).mass x ^ 2 = if x ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := by
    intro x
    rw [uniformLaw_mass]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp

/-! ## Rank bounds -/

/-- Theorem 7.1 for inputs labelled by binary vectors. Let `M i j ≡ φ i · ψ j (mod 2)`. If
`M i j = s i + t j` with probability at least `ρ`, the rational rank of `M` is at least
`c u²`, where `u = (H₂(φ X) + H₂(ψ Y) - n)/2 > 0` and `H₂` is collision entropy in bits. -/
theorem walsh_labels (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (I J : Type) [Fintype I] [Fintype J] (p : Law I) (r : Law J)
      (φ : I → Fin n → ZMod 2) (ψ : J → Fin n → ZMod 2) (M : Matrix I J ℤ),
    (∀ i j, (M i j : ZMod 2) = dot (φ i) (ψ j)) →
    0 < -bits (∑ x, (p.map φ).mass x ^ 2) + -bits (∑ y, (r.map ψ).mass y ^ 2) - n →
    (∃ (s : I → ℤ) (t : J → ℤ),
      ρ ≤ ∑ i, ∑ j, if M i j = s i + t j then p.mass i * r.mass j else 0) →
    c * ((-bits (∑ x, (p.map φ).mass x ^ 2) + -bits (∑ y, (r.map ψ).mass y ^ 2) - n) / 2) ^ 2 ≤
      ((M.map (fun a => (a : ℚ))).rank : ℝ) := by
  obtain ⟨c, hc, hL⟩ := integerLift_holds ρ hρ hρ1
  refine ⟨c, hc, fun n I J _ _ p r φ ψ M hM hu hagree => ?_⟩
  refine hL I J p r M ((-bits (∑ x, (p.map φ).mass x ^ 2) +
    -bits (∑ y, (r.map ψ).mass y ^ 2) - n) / 2) (by linarith) (fun f g hf hg => ?_) hagree
  have e : ∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * (if M i j % 2 = 0 then 1 else -1) =
      ∑ i, ∑ j, (p.mass i : ℂ) * r.mass j * f i * g j * dotPairing 2 n (φ i) (ψ j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [paritySign_eq_dotPairing (hM i j)]
  rw [e]
  have h := (perfect_dotPairing 2 n).norm_sum_labels_le_rpow p r φ ψ f g hf hg
  rwa [bits_card_binary] at h

/-- The claim `walsh` (Section 7, after Theorem 7.1). Let `M` be an integer matrix on the
binary `n`-cube with `M x y ≡ x · y (mod 2)`. If, for independent uniform inputs,
`M x y = s x + t y` with probability at least `ρ` for some integer offsets, the rational rank
of `M` is at least `c n²`, with `c > 0` depending only on `ρ`. Every `n ≥ 0` is allowed. -/
theorem walsh : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℤ),
    (∀ x y, (M x y : ZMod 2) = dot x y) →
    (∃ s t : (Fin n → ZMod 2) → ℤ,
      ρ ≤ ∑ x, ∑ y, if M x y = s x + t y then
        (uniformLaw (Finset.univ : Finset (Fin n → ZMod 2)) Finset.univ_nonempty).mass x *
          (uniformLaw (Finset.univ : Finset (Fin n → ZMod 2)) Finset.univ_nonempty).mass y
        else 0) →
    c * (n : ℝ) ^ 2 ≤ ((M.map (fun a => (a : ℚ))).rank : ℝ) := by
  intro ρ hρ hρ1
  obtain ⟨c, hc, hW⟩ := walsh_labels ρ hρ hρ1
  refine ⟨c / 4, by positivity, fun n M hM hagree => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hH : -bits (∑ x, ((uniformLaw (Finset.univ : Finset (Fin n → ZMod 2))
      Finset.univ_nonempty).map (fun x => x)).mass x ^ 2) = n := by
    rw [sum_sq_map_of_injective _ _ (fun _ _ h => h), sum_sq_uniformLaw, Finset.card_univ,
      bits_inv, neg_neg, bits_card_binary]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hW n _ _ _ _ (fun x => x) (fun y => y) M hM (by linarith) hagree
  rw [hH] at h
  linarith

end ApproximateDuality
