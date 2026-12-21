module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADTuple

/-! # Weighted compression on fibres

Theorem 2.1 (`compression_holds`) is applied to the law of a random tuple `Z` conditioned on
each value `s` of a label `S`, with accuracy `η = 1/50`. The fibrewise subgroup maps are
glued into a single map `B x = B_{S x} (Z x)`. Its average log size is an average of the
fibrewise sizes, and its record splits by the chain rule `ent_chain` into the entropy of `S`
plus the average conditional record entropy.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

section Fibres

variable {Ω σ G : Type} [Fintype Ω]

/-- The mass of a fibre times the conditional mass is the mass restricted to the fibre. -/
theorem pmass_mul_condLaw_mass (p : Law Ω) (S : Ω → σ) (s : σ) (ω : Ω) :
    pmass p.mass S s * (condLaw p S s).mass ω = if S ω = s then p.mass ω else 0 := by
  rcases (pmass_nonneg p S s).lt_or_eq with hs | hs
  · rw [condLaw_mass p S hs]
    by_cases hω : S ω = s
    · rw [ite_eq_left hω, ite_eq_left hω]
      field_simp
    · rw [ite_eq_right hω, ite_eq_right hω, mul_zero]
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
      split_ifs <;> simp [p.nonneg]).1 hs.symm
    rw [← hs, zero_mul]
    exact (h0 ω (Finset.mem_univ ω)).symm

/-- An average splits along the fibres of `S` into conditional averages. -/
theorem sum_mass_mul_fibre [Fintype σ] (p : Law Ω) (S : Ω → σ) (g : σ → Ω → ℝ) :
    ∑ ω, p.mass ω * g (S ω) ω =
      ∑ s, pmass p.mass S s * ∑ ω, (condLaw p S s).mass ω * g s ω := by
  simp_rw [Finset.mul_sum, ← mul_assoc, pmass_mul_condLaw_mass, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- A bound for every coefficient vector bounds the weighted mean over coefficient vectors. -/
theorem sum_mul_mean_le [Fintype σ] {q t : ℕ} (hq : 0 < q) (w : σ → ℝ)
    (e : σ → (Fin t → Fin q) → ℝ) (R : ℝ) (h : ∀ c, ∑ s, w s * e s c ≤ R) :
    ∑ s, w s * ((∑ c, e s c) / (q : ℝ) ^ t) ≤ R := by
  have hpos : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (by exact_mod_cast hq) t
  have e1 : ∑ s, w s * ((∑ c, e s c) / (q : ℝ) ^ t) =
      (∑ c, ∑ s, w s * e s c) / (q : ℝ) ^ t := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [e1, div_le_iff₀ hpos]
  calc ∑ c, ∑ s, w s * e s c ≤ ∑ _c : Fin t → Fin q, R := Finset.sum_le_sum fun c _ => h c
    _ = R * (q : ℝ) ^ t := by rw [Tuple.sum_const_coef, mul_comm]

variable [AddCommGroup G] {t : ℕ}

/-- The glued record relation is the level-set relation of the pair (record, label), so its
entropy obeys the chain rule over the label. -/
theorem recordEntropy_fibre_eq [Fintype σ] (p : Law Ω) (S : Ω → σ)
    (B : Ω → AddSubgroup G) (Z : Ω → Fin t → G) :
    recordEntropy p (fun x y => S x = S y ∧ B x = B y ∧ ∀ i, Z x i - Z y i ∈ B x) =
      ent p S + ∑ s, pmass p.mass S s * ent (condLaw p S s) (Tuple.record B Z) := by
  rw [← ent_chain, ent_eq_recordEntropy]
  congr 1
  funext x y
  simp only [Prod.mk.injEq, Tuple.record_eq_iff]
  exact propext and_comm

/-- On a non-null fibre the glued record has the entropy of the fibrewise record of the
law of `Z` on that fibre. -/
theorem ent_condLaw_record [Fintype G] (p : Law Ω) (S : Ω → σ) (s : σ)
    (hs : 0 < pmass p.mass S s) (B₀ : (Fin t → G) → AddSubgroup G) (Z : Ω → Fin t → G)
    (B : Ω → AddSubgroup G) (hB : ∀ ω, S ω = s → B ω = B₀ (Z ω)) :
    ent (condLaw p S s) (Tuple.record B Z) =
      recordEntropy ((condLaw p S s).map Z)
        (fun y y' => B₀ y = B₀ y' ∧ ∀ i, y i - y' i ∈ B₀ y) := by
  have hsupp : ∀ ω, 0 < (condLaw p S s).mass ω → S ω = s := by
    intro ω hω
    by_contra hne
    rw [condLaw_mass p S hs, ite_eq_right hne] at hω
    exact lt_irrefl _ hω
  have h1 : ent (condLaw p S s) (Tuple.record B Z) =
      ent (condLaw p S s) (fun ω => Tuple.record B₀ (fun y => y) (Z ω)) := by
    refine ent_congr_supp _ _ _ fun ω ω' hω hω' => ?_
    simp only [Tuple.record_eq_iff, hB ω (hsupp ω hω), hB ω' (hsupp ω' hω')]
  rw [h1, ent_map (condLaw p S s) ((condLaw p S s).map Z) Z (fun _ => rfl)
    (Tuple.record B₀ (fun y => y)), ent_eq_recordEntropy]
  congr 1
  funext y y'
  exact propext (Tuple.record_eq_iff B₀ (fun y => y) y y')

/-- Gluing fibrewise subgroup maps: size bounds `a h_s` and record bounds `b h_s` on each
fibre give size `a R` and record entropy `H(S) + b R` overall, when `∑ P(S = s) h_s ≤ R`. -/
theorem fibre_glue [Fintype σ] [Fintype G] (p : Law Ω) (S : Ω → σ) (Z : Ω → Fin t → G)
    (B₀ : σ → (Fin t → G) → AddSubgroup G) (h : σ → ℝ) (a b R : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : ∑ s, pmass p.mass S s * h s ≤ R)
    (h₁ : ∀ s, ∑ y, ((condLaw p S s).map Z).mass y * logSize (B₀ s y) ≤ a * h s)
    (h₂ : ∀ s, recordEntropy ((condLaw p S s).map Z)
      (fun y y' => B₀ s y = B₀ s y' ∧ ∀ i, y i - y' i ∈ B₀ s y) ≤ b * h s) :
    (∑ x, p.mass x * logSize (B₀ (S x) (Z x))) ≤ a * R ∧
      recordEntropy p (fun x y => S x = S y ∧ B₀ (S x) (Z x) = B₀ (S y) (Z y) ∧
        ∀ i, Z x i - Z y i ∈ B₀ (S x) (Z x)) ≤ ent p S + b * R := by
  constructor
  · refine (sum_mass_mul_fibre p S (fun s ω => logSize (B₀ s (Z ω)))).trans_le ?_
    calc ∑ s, pmass p.mass S s * ∑ ω, (condLaw p S s).mass ω * logSize (B₀ s (Z ω))
        ≤ ∑ s, pmass p.mass S s * (a * h s) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (pmass_nonneg p S s)
          exact (sum_map (condLaw p S s) ((condLaw p S s).map Z) Z (fun _ => rfl)
            (fun y => logSize (B₀ s y))).trans_le (h₁ s)
      _ = a * ∑ s, pmass p.mass S s * h s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ a * R := mul_le_mul_of_nonneg_left hR ha
  · rw [recordEntropy_fibre_eq p S (fun x => B₀ (S x) (Z x)) Z]
    have hterm : ∀ s, pmass p.mass S s *
        ent (condLaw p S s) (Tuple.record (fun x => B₀ (S x) (Z x)) Z) ≤
          pmass p.mass S s * (b * h s) := by
      intro s
      rcases (pmass_nonneg p S s).lt_or_eq with hs | hs
      · refine mul_le_mul_of_nonneg_left ?_ hs.le
        rw [ent_condLaw_record p S s hs (B₀ s) Z _
          fun ω hω => congrArg (fun u => B₀ u (Z ω)) hω]
        exact h₂ s
      · rw [← hs, zero_mul, zero_mul]
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
    have e : ∑ s, pmass p.mass S s * (b * h s) = b * ∑ s, pmass p.mass S s * h s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have := mul_le_mul_of_nonneg_left hR hb
    linarith

end Fibres

/-- Weighted compression on fibres: compressing the law of `Z` on each fibre of `S` with
`η = 1/50` gives one subgroup map whose mean log size is at most `1.02 R` and whose record,
together with `S`, costs at most `H(S) + C q³ R`. -/
theorem compression_on_fibres :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q t : ℕ, 2 ≤ q → 1 ≤ t →
    ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ x : G, q • x = 0) →
    ∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (S : Ω → G) (Z : Ω → Fin t → G) (R : ℝ),
    (∀ c : Fin t → Fin q, ∑ s, pmass p.mass S s *
      ent ((condLaw p S s).map Z) (fun z => ∑ i, (c i).val • z i) ≤ R) →
    ∃ B : Ω → AddSubgroup G,
      (∑ x, p.mass x * logSize (B x)) ≤ 102 / 100 * R ∧
      recordEntropy p (fun x y => S x = S y ∧ B x = B y ∧ ∀ i, Z x i - Z y i ∈ B x) ≤
        ent p S + C * (q : ℝ) ^ 3 * R := by
  obtain ⟨C₀, hC₀, hcomp⟩ := compression_holds
  refine ⟨50 * C₀, by linarith, ?_⟩
  intro q t hq ht G _ _ hqG Ω _ p S Z R hR
  have hfib : ∀ s : G, ∃ B₀ : (Fin t → G) → AddSubgroup G,
      (∑ y, ((condLaw p S s).map Z).mass y * logSize (B₀ y)) ≤
        (1 + 1 / 50) * ((∑ c : Fin t → Fin q,
          ent ((condLaw p S s).map Z) (fun z => ∑ i, (c i).val • z i)) / (q : ℝ) ^ t) ∧
      recordEntropy ((condLaw p S s).map Z)
          (fun y y' => B₀ y = B₀ y' ∧ ∀ i, y i - y' i ∈ B₀ y) ≤
        C₀ * (q : ℝ) ^ 3 * ((∑ c : Fin t → Fin q,
          ent ((condLaw p S s).map Z) (fun z => ∑ i, (c i).val • z i)) / (q : ℝ) ^ t) /
            (1 / 50) :=
    fun s => hcomp q t hq ht G hqG ((condLaw p S s).map Z) (1 / 50) (by norm_num) (by norm_num)
  choose B₀ hB₁ hB₂ using hfib
  have hmean := sum_mul_mean_le (by omega : 0 < q) (fun s => pmass p.mass S s)
    (fun s c => ent ((condLaw p S s).map Z) (fun z => ∑ i, (c i).val • z i)) R hR
  have hb : (0 : ℝ) ≤ 50 * C₀ * (q : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  obtain ⟨g₁, g₂⟩ := fibre_glue p S Z B₀ _ (1 + 1 / 50) (50 * C₀ * (q : ℝ) ^ 3) R
    (by norm_num) hb hmean hB₁ fun s => (hB₂ s).trans_eq (by ring)
  exact ⟨fun x => B₀ (S x) (Z x), g₁.trans_eq (by norm_num), g₂⟩

end ApproximateDuality
