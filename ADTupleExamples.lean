module

public import ADTupleProofs
public import ADExamples
public import ADNoise

/-! # Inputs for the Section 2 tuple claims and the signed-sum claims

Every `*_input` theorem is closed and unconditional.

* For the claims `bsg`, `move`, `reveal` and `signs`, the input applies the
  verified theorem through all of its leading binders at concrete data. That includes proofs of
  the mass equations of the conditional laws.
* For `common`, `fix`, `iteration` and `signed`, the input proves all
  ordinary hypotheses after the existential constant together at one concrete input.

The tuple examples use the shared diagonal law `Examples.diagonal` of two equal fair bits with
`q = 2`, `t = 2`, `G = ZMod 2` and `η = 1`, and project the hypothesis proofs of
`Examples.compression_example`. The conditional laws are the exposed `condLaw` and its images
under `Law.map`.
-/

public section
noncomputable section

open Classical

namespace ApproximateDuality.TupleExamples

/-- A conditional law `condLaw p S s` satisfies the mass equations of conditioning on any event
`c` equivalent to `S = s` of positive probability, whatever decidability instance is used. -/
theorem condLaw_mass_eq {Ω σ : Type} [Fintype Ω] (p : Law Ω) (S : Ω → σ) (s : σ)
    {c : Ω → Prop} {dc : DecidablePred c} (hc : ∀ y, c y ↔ S y = s) (x : Ω)
    (hs : 0 < ∑ y, if c y then p.mass y else 0) :
    (condLaw p S s).mass x =
      (if c x then p.mass x else 0) / ∑ y, if c y then p.mass y else 0 := by
  have e : (∑ y, if c y then p.mass y else 0) = pmass p.mass S s :=
    Finset.sum_congr rfl fun y _ => by
      by_cases h : c y
      · simp [h, (hc y).mp h]
      · have hn : ¬ S y = s := fun e => h ((hc y).mpr e)
        simp [h, hn]
  rw [e] at hs ⊢
  rw [condLaw_mass p S hs]
  by_cases h : c x
  · simp [h, (hc x).mp h]
  · have hn : ¬ S x = s := fun e => h ((hc x).mpr e)
    simp [h, hn]

/-- The image under `U` of `condLaw p S s` satisfies the mass equations of the law of `U`
given `S = s`, for events `c` and `d` equivalent to `S = s` and to `U = g ∧ S = s`. -/
theorem map_condLaw_mass_eq {Ω σ α : Type} [Fintype Ω] [Fintype α] (p : Law Ω) (S : Ω → σ)
    (s : σ) (U : Ω → α) (g : α) {c d : Ω → Prop} {dc : DecidablePred c}
    {dd : DecidablePred d} (hc : ∀ y, c y ↔ S y = s) (hd : ∀ y, d y ↔ U y = g ∧ S y = s)
    (hs : 0 < ∑ y, if c y then p.mass y else 0) :
    ((condLaw p S s).map U).mass g =
      (∑ y, if d y then p.mass y else 0) / ∑ y, if c y then p.mass y else 0 := by
  show (∑ y, if U y = g then (condLaw p S s).mass y else 0) = _
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [condLaw_mass_eq p S s hc y hs]
  by_cases h1 : U y = g
  · by_cases h2 : c y
    · have h3 : d y := (hd y).mpr ⟨h1, (hc y).mp h2⟩
      simp [h1, h2, h3, div_eq_mul_inv]
    · have h3 : ¬ d y := fun e => h2 ((hc y).mpr ((hd y).mp e).2)
      simp [h1, h2, h3]
  · have h3 : ¬ d y := fun e => h1 ((hd y).mp e).1
    simp [h1, h3]

/-- (bsg) for two independent fair bits `U = x 0` and `V = x 1` under the uniform law on
`(ZMod 2)^2`. The difference `S = U - V` takes both values, and `P s` is the law of `U` given
`S = s`. -/
theorem bsgClaim_verified_input :
    let p : Law (Fin 2 → ZMod 2) := uniformLaw Finset.univ Finset.univ_nonempty
    let P (s : ZMod 2) : Law (ZMod 2) := (condLaw p (fun x => x 0 - x 1) s).map (fun x => x 0)
    let HU := recordEntropy p (fun x y => x 0 = y 0)
    let HV := recordEntropy p (fun x y => x 1 = y 1)
    let HUV := recordEntropy p (fun x y => (x 0, x 1) = (y 0, y 1))
    let HS := recordEntropy p (fun x y => x 0 - x 1 = y 0 - y 1)
    ∑ x, p.mass x * (differenceEntropy (P (x 0 - x 1)) - quotientEntropy (P (x 0 - x 1)) ⊥) ≤
      6 * (HU + HV - HUV) + 4 * HS - 2 * HU - 2 * HV := by
  intro p P
  refine Tuple.bsgClaim_verified (Fin 2 → ZMod 2) (ZMod 2) p
    (fun x => x 0) (fun x => x 1) P ?_
  intro s g hs
  exact map_condLaw_mass_eq p (fun x => x 0 - x 1) s (fun x => x 0) g
    (c := fun x => x 0 - x 1 = s) (d := fun x => x 0 = g ∧ x 0 - x 1 = s)
    (dc := fun _ => Classical.propDecidable _)
    (dd := fun _ => @instDecidableAnd _ _ (propDecidable _) (propDecidable _))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hs

/-- (move) for `U = V` a fair bit and the zero subgroup. Here `U + V = 0`, and the bound
`H(V) ≤ 0 - 1 + 1 + 1` is attained. -/
theorem moveClaim_verified_input :
    let HU := recordEntropy fairBit (fun x y => x = y)
    let HV := recordEntropy fairBit (fun x y => x = y)
    let HUV := recordEntropy fairBit (fun x y => (x, x) = (y, y))
    recordEntropy fairBit (fun x y => x - y ∈ (⊥ : AddSubgroup (ZMod 2))) ≤
      recordEntropy fairBit (fun x y => x + x = y + y) - HU +
        recordEntropy fairBit (fun x y => x - y ∈ (⊥ : AddSubgroup (ZMod 2))) +
          (HU + HV - HUV) :=
  Tuple.moveClaim_verified (ZMod 2) (ZMod 2) fairBit (fun x => x) (fun x => x) ⊥

/-- (reveal) for the diagonal tuple of two equal fair bits, with `q = 2` and `t = 2`. The
conditional laws given the revealed pair `(T_v, T_z)` are `condLaw`. -/
theorem revealClaim_verified_input :
    let p := Examples.diagonal
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let N : ℝ := ((2 : ℕ) : ℝ) ^ 2
    let h := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / N
    let j := (∑ z, ∑ w, (recordEntropy p (fun x y => T z x = T z y) +
      recordEntropy p (fun x y => T w x = T w y) -
      recordEntropy p (fun x y => (T z x, T w x) = (T z y, T w y)))) / N ^ 2
    let j' := (∑ v, ∑ z, ∑ w, (recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y)) +
      recordEntropy p (fun x y => (T v x, T w x) = (T v y, T w y)) -
      recordEntropy p (fun x y => (T v x, T z x, T w x) = (T v y, T z y, T w y)) -
      recordEntropy p (fun x y => T v x = T v y))) / N ^ 3
    let P (v z : Fin 2 → Fin 2) (ℓ : ZMod 2 × ZMod 2) : Law (Fin 2 → ZMod 2) :=
      condLaw p (fun y => (T v y, T z y)) ℓ
    let h' (v z : Fin 2 → Fin 2) := ∑ x, p.mass x *
      ((∑ w, recordEntropy (P v z (T v x, T z x)) (fun a b => T w a = T w b)) / N)
    (∑ v, ∑ z, recordEntropy p (fun x y => (T v x, T z x) = (T v y, T z y))) / N ^ 2 ≤
        2 * h ∧
      (∑ v, ∑ z, h' v z) / N ^ 2 = h - j - j' ∧
      (∀ δ : ℝ, δ * h ≤ j ∨ δ * h ≤ j' → (∑ v, ∑ z, h' v z) / N ^ 2 ≤ (1 - δ) * h) := by
  have := Tuple.revealClaim_verified 2 2 Examples.compression_example.2.1 (ZMod 2)
    Examples.compression_example.2.2.2.1 Examples.diagonal
    (fun v z ℓ => condLaw Examples.diagonal
      (fun y => (Tuple.form v y, Tuple.form z y)) ℓ)
    fun v z ℓ x hs => condLaw_mass_eq Examples.diagonal
      (fun y => (Tuple.form v y, Tuple.form z y)) ℓ
      (c := fun y => (Tuple.form v y, Tuple.form z y) = ℓ)
      (dc := fun _ => @instDecidableEqProd _ _ (fun _ _ => propDecidable _)
        (fun _ _ => propDecidable _) _ _) (fun _ => Iff.rfl) x hs
  exact this

/-- (signs) on `ZMod 3`, where negation is not trivial, for the uniform law on `{0, 1}` (which
is not symmetric) and the difference `X₁ - X₂` of two draws. -/
theorem signsClaim_verified_input :
    let p := uniformLaw ({0, 1} : Finset (ZMod 3)) (Finset.insert_nonempty 0 {1})
    let neg : (Fin 2 → Bool) := ![false, true];
    -bits (∑ z, (∑ x : (Fin 2 → ZMod 3),
      @ite ℝ ((∑ i, if neg i then -x i else x i) = z) (Classical.propDecidable _)
        (∏ i, p.mass (x i)) 0) ^ 2) =
      -bits (∑ z, sumMass (fun _ : Fin 2 => p) z ^ 2) :=
  Tuple.signsClaim_verified (ZMod 3)
    (uniformLaw ({0, 1} : Finset (ZMod 3)) (Finset.insert_nonempty 0 {1})) 2 ![false, true]

/-- Ordinary hypotheses of (common) at the diagonal tuple with `q = 2` and `t = 2`: the order
condition, `2G = 0`, and the mass equations of the conditional laws `P v z s` of `T_z` given
`T_v = s` and `Q v s` of the tuple given `T_v = s`. Both values of `T_v` have positive
probability for `v = (1, 0)`, so these equations are not vacuous. -/
theorem commonClaim_verified_input :
    let p := Examples.diagonal
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let PT (v : Fin 2 → Fin 2) (s : ZMod 2) : ℝ := ∑ y, if T v y = s then p.mass y else 0
    let P (v z : Fin 2 → Fin 2) (s : ZMod 2) : Law (ZMod 2) := (condLaw p (T v) s).map (T z)
    let Q (v : Fin 2 → Fin 2) (s : ZMod 2) : Law (Fin 2 → ZMod 2) := condLaw p (T v) s
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
      (∀ v z s g, 0 < PT v s →
        (P v z s).mass g = (∑ y, if T z y = g ∧ T v y = s then p.mass y else 0) / PT v s) ∧
      (∀ v s x, 0 < PT v s → (Q v s).mass x = (if T v x = s then p.mass x else 0) / PT v s) ∧
      0 < PT ![1, 0] 0 ∧ 0 < PT ![1, 0] 1 := by
  intro p T PT P Q
  have hnn : ∀ s y, 0 ≤ if T ![1, 0] y = s then p.mass y else 0 := fun s y => by
    split_ifs
    · exact p.nonneg y
    · exact le_rfl
  refine ⟨Examples.compression_example.2.1, Examples.compression_example.2.2.2.1,
    fun v z s g hs => map_condLaw_mass_eq p (T v) s (T z) g (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) hs,
    fun v s x hs => condLaw_mass_eq p (T v) s (fun _ => Iff.rfl) x hs, ?_, ?_⟩
  · refine lt_of_lt_of_le Examples.compression_example.2.2.2.2.2.2.1
      (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ => hnn 0 y) (Finset.mem_univ 0)))
    simp [T, p]
  · refine lt_of_lt_of_le Examples.compression_example.2.2.2.2.2.2.2
      (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ => hnn 1 y) (Finset.mem_univ 1)))
    simp [T, p, Fin.sum_univ_two]

/-- Ordinary hypotheses of (fix) at the diagonal tuple with `q = 2`, `t = 2` and `η = 1`. The
mass equations of the inner clause are realised by `condLaw` for every label `L`. -/
theorem fixClaim_verified_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      (∀ (β : Type) (L : (Fin 2 → ZMod 2) → β) (ℓ : β) (x : Fin 2 → ZMod 2),
        0 < (∑ y, if L y = ℓ then Examples.diagonal.mass y else 0) →
        (condLaw Examples.diagonal L ℓ).mass x =
          (if L x = ℓ then Examples.diagonal.mass x else 0) /
            ∑ y, if L y = ℓ then Examples.diagonal.mass y else 0) :=
  ⟨Examples.compression_example.2.1, Examples.compression_example.2.2.2.1,
    Examples.compression_example.2.2.2.2.1, Examples.compression_example.2.2.2.2.2.1,
    fun _ L ℓ x hs => condLaw_mass_eq _ L ℓ (fun _ => Iff.rfl) x hs⟩

/-- Ordinary hypotheses of (iteration) at the diagonal tuple with `q = 2`, `t = 2` and
`η = 1`, whose law charges two different tuples. -/
theorem iterationClaim_verified_input :
    2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      0 < Examples.diagonal.mass 0 ∧ 0 < Examples.diagonal.mass 1 :=
  ⟨Examples.compression_example.2.1, Examples.compression_example.2.2.2.1,
    Examples.compression_example.2.2.2.2.1, Examples.compression_example.2.2.2.2.2.1,
    Examples.compression_example.2.2.2.2.2.2⟩

/-- Ordinary hypotheses of (signed) for the fair bit on `ZMod 2`, which has slope `1`,
uniformly in the exponent `C₀`: `t = ⌈2^C₀⌉₊` copies satisfy the length condition. -/
theorem signedClaim_verified_input :
    ∀ C₀ : ℝ, 2 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ 0 < (1 : ℝ) ∧
      (∀ (B : AddSubgroup (ZMod 2)) (x : ZMod 2),
        cosetMass fairBit B x ≤ (B.index : ℝ) ^ (-(1 : ℝ))) ∧
      ((2 : ℕ) : ℝ) ^ C₀ / 1 ≤ (⌈((2 : ℕ) : ℝ) ^ C₀⌉₊ : ℕ) := by
  intro C₀
  refine ⟨Examples.compression_example.2.1, Examples.compression_example.2.2.2.1,
    zero_lt_one, fun B x => ?_, by rw [div_one]; exact Nat.le_ceil _⟩
  have : Fact (Nat.card (ZMod 2)).Prime := ⟨by rw [Nat.card_zmod]; exact Nat.prime_two⟩
  rcases B.eq_bot_or_eq_top_of_prime_card with rfl | rfl
  · rw [AddSubgroup.index_bot, Nat.card_zmod, Nat.cast_ofNat, Real.rpow_neg_one]
    simp [cosetMass, sub_eq_zero, fairBit_mass]
  · simp [cosetMass, fairBit.total]

/-- Both inequalities at the explicit constant for the biased bit. -/
theorem marton_128_applied :
    let p := Dependent.quarterBit
    ∃ H : AddSubgroup (ZMod 2),
      let h := quotientEntropy p ⊥
      let cost := 128 * ((2 : ℕ) : ℝ) ^ 3 * (differenceEntropy p - h)
      quotientEntropy p H ≤ cost ∧ logSize H ≤ h + cost :=
  marton_128 2 le_rfl _ (by decide) Dependent.quarterBit

/-- The projection estimate (2.1) for a biased bit. -/
theorem marton_applied :
    let p := Dependent.quarterBit
    ∃ K : ℝ, 1 ≤ K ∧ ∃ H : AddSubgroup (ZMod 2),
      let h := quotientEntropy p ⊥
      let cost := K * ((2 : ℕ) : ℝ) ^ 3 * (differenceEntropy p - h)
      quotientEntropy p H ≤ cost ∧ logSize H ≤ h + cost := by
  obtain ⟨K, hK, h⟩ := marton_holds
  exact ⟨K, hK, h 2 le_rfl _ (by decide) Dependent.quarterBit⟩

/-- Project in a positive fibre of the first coordinate. -/
theorem commonClaim_applied :
    let p := Examples.diagonal
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let R := (condLaw p (T ![1, 0]) 0).map (T ![0, 1])
    ∃ C : ℝ, 1 ≤ C ∧ ∃ H : AddSubgroup (ZMod 2),
      quotientEntropy R H ≤
        C * ((2 : ℕ) : ℝ) ^ 3 * (differenceEntropy R - quotientEntropy R ⊥) := by
  intro p T R
  obtain ⟨C, hC, h⟩ := Tuple.commonClaim_verified
  obtain ⟨hq, kill, _⟩ := commonClaim_verified_input
  obtain ⟨B, hr, _⟩ := h 2 2 hq _ kill p
    (fun v z s => (condLaw p (T v) s).map (T z)) (fun v s => condLaw p (T v) s)
    (fun v z s g hs => map_condLaw_mass_eq p (T v) s (T z) g
      (d := fun x => T z x = g ∧ T v x = s)
      (dd := fun _ => @instDecidableAnd _ _ (propDecidable _) (propDecidable _))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) hs)
    (fun v s x hs => condLaw_mass_eq p (T v) s (fun _ => Iff.rfl) x hs)
  refine ⟨C, hC, B ![1, 0] ![0, 1] 0, (hr ![1, 0] ![0, 1] 0 ?_).1⟩
  refine lt_of_lt_of_le Examples.compression_input.2.2.2.2.2.1
    (le_trans (le_of_eq ?_) (Finset.single_le_sum ?_ (Finset.mem_univ 0)))
  · simp [p]
  · intro x _
    split_ifs
    · exact p.nonneg x
    · exact le_rfl

/-- Choose the label from the fixing argument and condition on that label. -/
theorem fixClaim_applied :
    let p := Examples.diagonal
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let a := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / ((2 : ℕ) : ℝ) ^ 2
    ∃ (β : Type) (L : (Fin 2 → ZMod 2) → β) (B : β → AddSubgroup (ZMod 2)),
      Tuple.linearLabel 2 id L ∧ recordEntropy p (fun x y => L x = L y) ≤ 4 * a ∧
      let Q := condLaw p L
      let a' := ∑ x, p.mass x *
        ((∑ w, recordEntropy (Q (L x)) (fun u v => T w u - T w v ∈ B (L x))) / ((2 : ℕ) : ℝ) ^ 2)
      (∑ x, p.mass x * logSize (B (L x))) + (1 + 1) * a' ≤ (1 + 1) * a := by
  obtain ⟨_, _, _, h⟩ := Tuple.fixClaim_verified
  obtain ⟨hq, kill, h₀, h₁, hmass⟩ := fixClaim_verified_input
  obtain ⟨_, _, β, L, B, hl, he, hk⟩ := h 2 2 hq _ kill Examples.diagonal 1 h₀ h₁
  exact ⟨β, L, B, hl, he, (hk (condLaw Examples.diagonal L) (hmass β L)).1⟩

theorem iterationClaim_applied :
    let p := Examples.diagonal
    let T (z : Fin 2 → Fin 2) (x : Fin 2 → ZMod 2) : ZMod 2 := ∑ i, (z i).val • x i
    let a := (∑ z, recordEntropy p (fun x y => T z x = T z y)) / ((2 : ℕ) : ℝ) ^ 2
    ∃ (B : (Fin 2 → ZMod 2) → AddSubgroup (ZMod 2)),
      (∑ x, p.mass x * logSize (B x)) ≤ (1 + 1) * a := by
  obtain ⟨_, _, _, h⟩ := Tuple.iterationClaim_verified
  obtain ⟨hq, kill, h₀, h₁, _⟩ := iterationClaim_verified_input
  obtain ⟨B, hb, _⟩ := h 2 2 hq _ kill Examples.diagonal 1 h₀ h₁
  exact ⟨B, hb⟩

/-- Take all signs positive at a length supplied by the uniform slope test. -/
theorem signedClaim_applied :
    ∃ t : ℕ, 9 / 10 * bits (Fintype.card (ZMod 2)) ≤
      -bits (∑ z, sumMass (fun _ : Fin t => fairBit) z ^ 2) := by
  obtain ⟨C, _, h⟩ := Tuple.signedClaim_verified
  obtain ⟨hq, kill, hα, hs, ht⟩ := signedClaim_verified_input C
  refine ⟨⌈((2 : ℕ) : ℝ) ^ C⌉₊, ?_⟩
  simpa only [sumMass, Bool.false_eq_true, ite_false] using
    h 2 hq _ kill fairBit 1 hα hs _ ht (fun _ => false)

end ApproximateDuality.TupleExamples
