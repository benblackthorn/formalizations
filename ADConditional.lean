module

public import ADNoise

/-! # Conditional weighted forms (Section 4)

The direct conditional form bound. Write `S = Y₁ + Y₂` for the sum of the last two block
sums and condition on `S`. If the block `Z` and the noise `Y₁` are conditionally independent
given `S`, then the conditional laws of `Z` and of `Y₁` feed into `digits_fin`:

* the conditional subset sums `H(T_r(Z) + Y₁ | S)` are at most `H(T_r(Z) + Y₁) ≤ d`, by the
  chain rule and `H(X, S) - H(S) ≤ H(X)`;
* the conditional noise entropy `H(Y₁ | S) = H(Y₁, S) - H(S)` is at least `d - 3 e`, by the
  joint entropy bound of `blocks_noise`;
* the conditional doubling `Δ(Y₁ | S)` is at most `18 e`, again by `blocks_noise`.

Here `e = d - d_a`. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

section ConditionalForms

variable {G Ω : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]

/-- Conditioning does not increase entropy: `∑ₛ P(S = s) H(X | S = s) ≤ H(X)`, since the
left side is `H(X, S) - H(S)`. -/
theorem sum_condLaw_ent_le {σ α : Type} [Fintype σ] (p : Law Ω) (X : Ω → α) (S : Ω → σ) :
    ∑ s, pmass p.mass S s * ent (condLaw p S s) X ≤ ent p X := by
  have h1 := ent_chain p X S
  have h2 := ent_pair_le p X S
  linarith

/-- If `Z` and `Y₁` are independent under the conditional law given `S = s`, then the noisy
entropy of the two conditional marginals is the conditional entropy of `T_r(Z) + Y₁`. -/
theorem noisyEnt_condLaw {ι σ : Type} [Fintype ι] (p : Law Ω) (Z : Ω → ι → G) (Y₁ : Ω → G)
    (S : Ω → σ) (s : σ)
    (hind : ∀ z y, pmass (condLaw p S s).mass (fun i => (Z i, Y₁ i)) (z, y) =
      pmass (condLaw p S s).mass Z z * pmass (condLaw p S s).mass Y₁ y)
    (r : ι → ℕ) :
    noisyEnt ((condLaw p S s).map Z) ((condLaw p S s).map Y₁) r =
      ent (condLaw p S s) (fun x => (∑ i, r i • Z x i) + Y₁ x) :=
  (ent_map (condLaw p S s) (((condLaw p S s).map Z).prod ((condLaw p S s).map Y₁))
    (fun x => (Z x, Y₁ x)) (fun w => (hind w.1 w.2).symm) (fun w => form r w.1 + w.2)).symm

/-- Conditional subset sums: if `Z` and `Y₁` are conditionally independent given `S` and
`H(T_r(Z) + Y₁) ≤ d`, then the weighted conditional noisy entropy of `T_r` is at most `d`. -/
theorem condNoisyEnt_condLaw_le {ι σ : Type} [Fintype ι] [Fintype σ] (p : Law Ω)
    (Z : Ω → ι → G) (Y₁ : Ω → G) (S : Ω → σ) (d : ℝ)
    (hind : ∀ s, 0 < pmass p.mass S s → ∀ z y,
      pmass (condLaw p S s).mass (fun i => (Z i, Y₁ i)) (z, y) =
        pmass (condLaw p S s).mass Z z * pmass (condLaw p S s).mass Y₁ y)
    (r : ι → ℕ) (hr : ent p (fun x => (∑ i, r i • Z x i) + Y₁ x) ≤ d) :
    condNoisyEnt (fun s => pmass p.mass S s) (fun s => (condLaw p S s).map Z)
      (fun s => (condLaw p S s).map Y₁) r ≤ d := by
  have hterm : ∀ s, pmass p.mass S s *
      noisyEnt ((condLaw p S s).map Z) ((condLaw p S s).map Y₁) r =
      pmass p.mass S s * ent (condLaw p S s) (fun x => (∑ i, r i • Z x i) + Y₁ x) := by
    intro s
    rcases (pmass_nonneg p S s).lt_or_eq with hs | hs
    · rw [noisyEnt_condLaw p Z Y₁ S s (hind s hs) r]
    · rw [← hs, zero_mul, zero_mul]
  calc condNoisyEnt (fun s => pmass p.mass S s) (fun s => (condLaw p S s).map Z)
        (fun s => (condLaw p S s).map Y₁) r
      = ∑ s, pmass p.mass S s * ent (condLaw p S s) (fun x => (∑ i, r i • Z x i) + Y₁ x) :=
        Finset.sum_congr rfl fun s _ => hterm s
    _ ≤ ent p (fun x => (∑ i, r i • Z x i) + Y₁ x) := sum_condLaw_ent_le p _ S
    _ ≤ d := hr

/-- Conditional noise entropy: `H(Y₁ | S) = H(Y₁, S) - H(S) ≥ d - 3e` whenever
`H(Y₁, S) ≥ 2d - 3e` and `H(S) ≤ d`. -/
theorem cond_noise_lower {σ : Type} [Fintype σ] (p : Law Ω) (Y₁ : Ω → G) (S : Ω → σ)
    (d e : ℝ) (hS : ent p S ≤ d) (hj : 2 * d - 3 * e ≤ ent p (fun x => (Y₁ x, S x))) :
    d - 3 * e ≤ ∑ s, pmass p.mass S s * quotientEntropy ((condLaw p S s).map Y₁) ⊥ := by
  have hterm : ∀ s, pmass p.mass S s * quotientEntropy ((condLaw p S s).map Y₁) ⊥ =
      pmass p.mass S s * ent (condLaw p S s) Y₁ := fun s => by
    rw [← ent_id_eq_quotientEntropy, ← ent_eq_map]
  rw [Finset.sum_congr rfl fun s _ => hterm s]
  have hc := ent_chain p Y₁ S
  linarith

/-- The direct conditional weighted form bound for a block indexed by any finite type. -/
theorem conditional_forms_index {ι : Type} [Fintype ι] (p : Law Ω) (Z : Ω → ι → G)
    (Y₁ Y₂ : Ω → G) (d da : ℝ)
    (hS : ent p (fun x => Y₁ x + Y₂ x) ≤ d) (h₁ : ent p Y₁ ≤ d) (h₂ : ent p Y₂ ≤ d)
    (hatom : ∀ x, 0 < p.mass x → atom p (fun w => (Y₁ w, Y₂ w)) x ≤ (2 : ℝ) ^ (d - 3 * da))
    (hsub : ∀ r : ι → ℕ, (∀ i, r i ≤ 1) →
      ent p (fun x => (∑ i, r i • Z x i) + Y₁ x) ≤ d)
    (hind : ∀ s, 0 < pmass p.mass (fun x => Y₁ x + Y₂ x) s → ∀ z y,
      pmass (condLaw p (fun x => Y₁ x + Y₂ x) s).mass (fun i => (Z i, Y₁ i)) (z, y) =
        pmass (condLaw p (fun x => Y₁ x + Y₂ x) s).mass Z z *
          pmass (condLaw p (fun x => Y₁ x + Y₂ x) s).mass Y₁ y)
    (q : ℕ) (c : ι → Fin q) :
    ∑ s, pmass p.mass (fun x => Y₁ x + Y₂ x) s *
      ent ((condLaw p (fun x => Y₁ x + Y₂ x) s).map Z) (fun z => ∑ i, (c i).val • z i) ≤
      d + 57 * Nat.clog 2 q * (d - da) := by
  obtain ⟨hjoint, hdelta⟩ := blocks_noise p Y₁ Y₂ d da hS h₁ h₂ hatom
  have hj : ent p (fun x => (Y₁ x, Y₂ x)) = ent p (fun x => (Y₁ x, Y₁ x + Y₂ x)) :=
    ent_congr _ _ _ fun x x' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_left_cancel h2⟩
  exact digits_fin (fun s => pmass p.mass (fun x => Y₁ x + Y₂ x) s)
    (pmass_nonneg p _) (fun s => (condLaw p (fun x => Y₁ x + Y₂ x) s).map Z)
    (fun s => (condLaw p (fun x => Y₁ x + Y₂ x) s).map Y₁) d (d - da)
    (fun r hr => condNoisyEnt_condLaw_le p Z Y₁ _ d hind r (hsub r hr))
    (cond_noise_lower p Y₁ _ d (d - da) hS (hjoint.trans_eq hj)) hdelta q c

/-- The direct conditional weighted form bound. Condition on `S = Y₁ + Y₂`, where the block
`Z` and the noise `Y₁` are conditionally independent given `S`. If `S`, `Y₁`, `Y₂` and every
subset sum `T_r(Z) + Y₁` have entropy at most `d` and every atom of `(Y₁, Y₂)` is at most
`2^{d - 3 d_a}`, then every form with coefficients in `{0, …, q-1}` satisfies
`H(T_c(Z) | S) ≤ d + 57 ⌈log₂ q⌉ (d - d_a)`. -/
theorem conditional_forms {G Ω : Type} [Fintype G] [AddCommGroup G] [Fintype Ω] {t : ℕ}
    (p : Law Ω) (Z : Ω → Fin t → G) (Y₁ Y₂ : Ω → G) (d da : ℝ)
    (hS : ent p (fun x => Y₁ x + Y₂ x) ≤ d) (h₁ : ent p Y₁ ≤ d) (h₂ : ent p Y₂ ≤ d)
    (hatom : ∀ x, 0 < p.mass x → atom p (fun w => (Y₁ w, Y₂ w)) x ≤ (2 : ℝ) ^ (d - 3 * da))
    (hsub : ∀ r : Fin t → ℕ, (∀ i, r i ≤ 1) →
      ent p (fun x => (∑ i, r i • Z x i) + Y₁ x) ≤ d)
    (hind : ∀ s, 0 < pmass p.mass (fun x => Y₁ x + Y₂ x) s →
      let u := condLaw p (fun x => Y₁ x + Y₂ x) s
      ∀ z y, pmass u.mass (fun i => (Z i, Y₁ i)) (z,y) =
        pmass u.mass Z z * pmass u.mass Y₁ y)
    (q : ℕ) (c : Fin t → Fin q) :
    ∑ s, pmass p.mass (fun x => Y₁ x + Y₂ x) s *
      ent ((condLaw p (fun x => Y₁ x + Y₂ x) s).map Z) (fun z => ∑ i, (c i).val • z i) ≤
      d + 57 * Nat.clog 2 q * (d - da) := by
  have h := conditional_forms_index p Z Y₁ Y₂ d da hS h₁ h₂ hatom hsub hind q c
  convert h using 5

end ConditionalForms

end ApproximateDuality
