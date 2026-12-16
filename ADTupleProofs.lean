module

public import ApproximateDuality
import ADTuple
import ADMarton
import ADSigns
import ADSigned

/-! # Proofs of the Section 2 claims and of the signed-sum claims

Each `*_verified` theorem proves the statement of the same name in `ApproximateDuality` from
the descent machinery of `ADTuple` (`bsg`, `move`, `reveal_identity`, `bsg_forms`,
`common_move`, `step`, `descent_paths`), from `nine_of_slope` in `ADSigned` and from
`signed_collision` in `ADSigns`. The private lemmas below identify the conditional laws given by
mass equations with `cond` and `push`, and membership relations with quotient labels.
-/

public section
noncomputable section

open Classical

namespace ApproximateDuality.Tuple

variable {Ω β : Type} [Fintype Ω]

/-- A label probability written with the event on the left, for any equivalent event. -/
private theorem sum_eq_prob (p : Law Ω) (L : Ω → β) (ℓ : β) {c : Ω → Prop} [DecidablePred c]
    (hc : ∀ y, c y ↔ L y = ℓ) : (∑ y, if c y then p.mass y else 0) = prob p L ℓ := by
  unfold prob
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : c y
  · have e : ℓ = L y := ((hc y).mp h).symm
    simp [h, e]
  · have e : ¬ ℓ = L y := fun e => h ((hc y).mpr e.symm)
    simp [h, e]

/-- A law given by the mass equations of conditioning on an event equivalent to `L = L x`
is the conditional law `cond p L (L x)`. -/
private theorem cond_eq_of (p : Law Ω) (L : Ω → β) {x : Ω} (hx : p.mass x ≠ 0)
    {c : Ω → Prop} {dc : DecidablePred c} (hc : ∀ y, c y ↔ L y = L x) {Q : Law Ω}
    (hQ : ∀ y, 0 < (∑ y', if c y' then p.mass y' else 0) →
      Q.mass y = (if c y then p.mass y else 0) / ∑ y', if c y' then p.mass y' else 0) :
    Q = cond p L (L x) := by
  have hs := sum_eq_prob p L (L x) hc
  have hpos := prob_pos p L hx
  refine law_ext fun y => ?_
  rw [hQ y (by rw [hs]; exact hpos), hs, cond_mass p L hpos]
  by_cases h : c y
  · have e : L x = L y := ((hc y).mp h).symm
    simp [h, e]
  · have e : ¬ L x = L y := fun e => h ((hc y).mpr e.symm)
    simp [h, e]

/-- A law given by the mass equations of `U` conditional on `L = L x` is the image of the
conditional law `cond p L (L x)` under `U`. -/
private theorem push_eq_of {G : Type} [Fintype G] (p : Law Ω) (L : Ω → β) (U : Ω → G) {x : Ω}
    (hx : p.mass x ≠ 0) {Q : Law G}
    (hQ : ∀ g, 0 < (∑ y, if L y = L x then p.mass y else 0) →
      Q.mass g = (∑ y, if U y = g ∧ L y = L x then p.mass y else 0) /
        ∑ y, if L y = L x then p.mass y else 0) :
    Q = push (cond p L (L x)) U := by
  have hs := sum_eq_prob p L (L x) fun y => Iff.rfl
  have hpos := prob_pos p L hx
  refine law_ext fun g => ?_
  rw [hQ g (by rw [hs]; exact hpos), push_mass,
    ← sum_eq_prob (cond p L (L x)) U g (c := fun y => U y = g) fun y => Iff.rfl, hs,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cond_mass p L hpos]
  by_cases h1 : U y = g
  · by_cases h2 : L y = L x
    · simp [h1, h2, div_eq_mul_inv]
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

/-- The entropy of a label modulo `B` is the record entropy of the coset relation. -/
private theorem rec_quot {G : Type} [AddCommGroup G] (p : Law Ω) (f : Ω → G)
    (B : AddSubgroup G) :
    ent p (fun x => (f x : G ⧸ B)) = recordEntropy p (fun x y => f x - f y ∈ B) := by
  unfold ent
  congr 1
  funext x y
  show ((f x : G ⧸ B) = (f y : G ⧸ B)) = (f x - f y ∈ B)
  rw [QuotientAddGroup.eq, neg_add_eq_sub, sub_mem_comm_iff]

/-- The mean parameter of a tuple modulo `B`, through the coset relations of the forms. -/
private theorem hpar_quot {G : Type} [AddCommGroup G] {q t : ℕ} (μ : Law Ω)
    (Y : Ω → Fin t → G) (B : AddSubgroup G) :
    hpar q μ (fun y i => (Y y i : G ⧸ B)) =
      (∑ w : Fin t → Fin q, recordEntropy μ (fun a b => form w (Y a) - form w (Y b) ∈ B)) /
        (q : ℝ) ^ t := by
  unfold hpar
  simp only [form_mk, rec_quot]

/-- Claim `bsg`, from `Tuple.bsg` with `S = U - V`. -/
theorem bsgClaim_verified : bsgClaim := by
  intro Ω G _ _ _ p U V P hP
  have key := bsg p U V (fun x => U x - V x) fun _ => rfl
  have e : ∀ x, p.mass x * (differenceEntropy (P (U x - V x)) -
      quotientEntropy (P (U x - V x)) ⊥) =
      p.mass x * defect (push (cond p (fun y => U y - V y) (U x - V x)) U) := fun x => by
    by_cases hx : p.mass x = 0
    · simp [hx]
    · rw [push_eq_of p (fun y => U y - V y) U hx (hP (U x - V x))]
      rfl
  show ∑ x, p.mass x * (differenceEntropy (P (U x - V x)) -
      quotientEntropy (P (U x - V x)) ⊥) ≤
    6 * (ent p U + ent p V - ent p (fun x => (U x, V x))) + 4 * ent p (fun x => U x - V x) -
      2 * ent p U - 2 * ent p V
  rw [Finset.sum_congr rfl fun x _ => e x]
  linarith

/-- Claim `move`, from `Tuple.move`. -/
theorem moveClaim_verified : moveClaim := by
  intro Ω G _ _ p U V B
  have key := move p U V B
  rw [rec_quot, rec_quot] at key
  show recordEntropy p (fun x y => V x - V y ∈ B) ≤
    ent p (fun x => U x + V x) - ent p U + recordEntropy p (fun x y => U x - U y ∈ B) +
      (ent p U + ent p V - ent p (fun x => (U x, V x)))
  linarith

/-- Claim `signs`, from `signed_collision` with equal laws. -/
theorem signsClaim_verified : signsClaim := by
  intro G _ _ p t neg
  rw [signed_collision (fun _ : Fin t => p) neg]

/-- Claim `signed`: `nine_of_slope` with the exponent of `nine_holds`, after removing the signs
by `signed_collision`. -/
theorem signedClaim_verified : signedClaim := by
  obtain ⟨C, hC, h9⟩ := nine_holds
  refine ⟨C, hC, fun q hq G _ _ hqG p α hα hs t ht neg => ?_⟩
  rw [signed_collision (fun _ : Fin t => p) neg]
  exact nine_of_slope h9 hq hqG hα hs ht

/-- Claim `reveal`: `reveal_identity` with the chain rule `cond_hpar` for the pair label. -/
theorem revealClaim_verified : revealClaim := by
  intro q t hq G _ _ hqG p T N h j j' P hP h'
  have : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hN : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have hJ := jsum_nonneg (q := q) p (fun x => x)
  have hJ' := jsum'_nonneg (q := q) p (fun x => x)
  have eh : ∀ v z, (q : ℝ) ^ t * h' v z = ∑ w : Fin t → Fin q,
      (ent p (fun x => (form v x, form z x, form w x)) - ent p (fun x => (form v x, form z x))) :=
      by
    intro v z
    have e1 : h' v z = ∑ x, p.mass x *
        hpar q (cond p (fun y => (form v y, form z y)) (form v x, form z x)) (fun y => y) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : p.mass x = 0
        · simp [hx]
        · rw [cond_eq_of p (fun y => (form v y, form z y)) hx (fun y => Iff.rfl)
            (hP v z (T v x, T z x))]
          rfl
    rw [e1, cond_hpar hq0]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ent_congr p (fun x => ((form v x, form z x), form w x))
      (fun x => (form v x, form z x, form w x)) (fun x y _ _ => by simp [and_assoc])]
  have hsum := reveal_identity (q := q) p (fun x => x)
  rw [← hpar_mul hq0 p (fun x => x)] at hsum
  have hS : (q : ℝ) ^ t * ∑ v, ∑ z, h' v z =
      (q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p (fun x => x))) -
        (q : ℝ) ^ t * jsum q p (fun x => x) - jsum' q p (fun x => x) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => eh v z
  have hmean : (∑ v, ∑ z, h' v z) / N ^ 2 = h - j - j' := by
    show (∑ v, ∑ z, h' v z) / ((q : ℝ) ^ t) ^ 2 = hpar q p (fun x => x) -
      jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2 - jsum' q p (fun x => x) / ((q : ℝ) ^ t) ^ 3
    have hN0 : (q : ℝ) ^ t ≠ 0 := hN.ne'
    rw [div_eq_iff (by positivity)]
    apply mul_left_cancel₀ hN0
    rw [hS]
    field_simp
  refine ⟨?_, hmean, fun δ hδ => ?_⟩
  · show (∑ v, ∑ z, ent p (fun x => (form v x, form z x))) / ((q : ℝ) ^ t) ^ 2 ≤
      2 * hpar q p (fun x => x)
    have c1 : ∑ v, ∑ z, ent p (fun x => (form v x, form z x)) ≤
        ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q,
          (ent p (fun x => form v x) + ent p (fun x => form z x)) :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ent_pair_le p _ _
    have c2 : ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q,
        (ent p (fun x => form v x) + ent p (fun x => form z x)) =
          2 * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p (fun x => x))) := by
      rw [hpar_mul hq0]
      simp only [Finset.sum_add_distrib, sum_const_coef, ← Finset.mul_sum]
      ring
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hmean]
    have hj : 0 ≤ j := div_nonneg hJ (by positivity)
    have hj' : 0 ≤ j' := div_nonneg hJ' (pow_pos hN 3).le
    rcases hδ with hc | hc <;> linarith

/-- Claim `common`: `bsg_forms` and `sum_bsgR` bound the mean defect, the Marton bounds of the
chosen subgroups and `cond_ent_le` give the projected entropy and the sizes, and `common_move`
with `sum_moveX` gives the projected tuple. -/
theorem commonClaim_verified : commonClaim := by
  obtain ⟨C, hC, hM⟩ := marton_holds
  refine ⟨C, hC, ?_⟩
  intro q t hq G _ _ hqG p T N h j j' PT A P Q hP hQ
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 1 ≤ A := by unfold A; nlinarith
  choose B hB using fun v z s => hM q hq G hqG (P v z s)
  refine ⟨B, fun v z s _ => hB v z s, ?_⟩
  intro h'
  have : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hN : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have hN0 : (q : ℝ) ^ t ≠ 0 := hN.ne'
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hJ' := jsum'_nonneg (q := q) p (fun x => x)
  have eP : ∀ v z x, p.mass x ≠ 0 → P v z (T v x) =
      push (cond p (fun y => form v y) (form v x)) (fun y => form z y) := fun v z x hx =>
    push_eq_of p (fun y => form v y) (fun y => form z y) hx (hP v z (T v x))
  have hD : ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ x, p.mass x *
      defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) ≤
      6 * jsum q p (fun x => x) := by
    rw [← sum_bsgR p (fun x => x)]
    exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ =>
      bsg_forms hqG p (fun x => x) v z
  have eD : ∀ v z, ∑ x, p.mass x * (differenceEntropy (P v z (T v x)) -
      quotientEntropy (P v z (T v x)) ⊥) = ∑ x, p.mass x *
        defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) :=
    fun v z => Finset.sum_congr rfl fun x _ => by
      by_cases hx : p.mass x = 0
      · simp [hx]
      · rw [eP v z x hx]
        rfl
  have eQ : ∀ v z, ∑ x, p.mass x * quotientEntropy (P v z (T v x)) (B v z (T v x)) ≤
      A * ∑ x, p.mass x *
        defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) := by
    intro v z
    rw [← eD v z, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : p.mass x = 0
    · simp [hx]
    · have hb := (hB v z (T v x)).1
      nlinarith [mul_le_mul_of_nonneg_left hb (p.nonneg x)]
  have eS : ∀ v z, ∑ x, p.mass x * logSize (B v z (T v x)) ≤ ent p (fun y => form z y) +
      A * ∑ x, p.mass x *
        defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) := by
    intro v z
    have h2 := cond_ent_le p (fun y => form v y) (fun y => form z y)
    have h3 : ∑ x, p.mass x * logSize (B v z (T v x)) ≤
        ∑ x, p.mass x * ent (cond p (fun y => form v y) (form v x)) (fun y => form z y) +
          A * ∑ x, p.mass x *
            defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : p.mass x = 0
      · simp [hx]
      · have hb := (hB v z (T v x)).2
        rw [eP v z x hx, quotientEntropy_push, ent_mk_bot] at hb
        rw [defect, quotientEntropy_push, ent_mk_bot]
        nlinarith [mul_le_mul_of_nonneg_left hb (p.nonneg x)]
    linarith
  have eH : ∀ v z, (q : ℝ) ^ t * h' v z ≤ (q : ℝ) ^ t * (A * ∑ x, p.mass x *
      defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y))) +
      ∑ w, moveX p (fun x => x) v z w := by
    intro v z
    have e1 : h' v z = ∑ x, p.mass x * hpar q (cond p (fun y => form v y) (form v x))
        (fun y i => (y i : G ⧸ B v z (form v x))) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : p.mass x = 0
        · simp [hx]
        · rw [cond_eq_of p (fun y => form v y) hx (fun y => Iff.rfl) (hQ v (T v x)), hpar_quot]
          rfl
    have e2 : ∑ x, p.mass x * ent (cond p (fun y => form v y) (form v x))
        (fun y => ((form z y : G) : G ⧸ B v z (form v x))) =
        ∑ x, p.mass x * quotientEntropy (P v z (T v x)) (B v z (T v x)) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : p.mass x = 0
        · simp [hx]
        · rw [eP v z x hx, quotientEntropy_push]
          rfl
    have e3 := common_move hqG p (fun x => x) v z (B v z)
    rw [Finset.sum_add_distrib, sum_const_coef, e2] at e3
    rw [e1]
    linarith [mul_le_mul_of_nonneg_left (eQ v z) hN.le]
  have hH : (q : ℝ) ^ t * ∑ v, ∑ z, h' v z ≤
      (q : ℝ) ^ t * (A * (6 * jsum q p (fun x => x))) + jsum' q p (fun x => x) := by
    have s1 : (q : ℝ) ^ t * ∑ v, ∑ z, h' v z ≤
        ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ((q : ℝ) ^ t * (A * ∑ x, p.mass x *
          defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y))) +
          ∑ w, moveX p (fun x => x) v z w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => eH v z
    have s2 : ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ((q : ℝ) ^ t * (A * ∑ x, p.mass x *
        defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y))) +
        ∑ w, moveX p (fun x => x) v z w) =
        (q : ℝ) ^ t * (A * ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ x, p.mass x *
          defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y))) +
        jsum' q p (fun x => x) := by
      rw [← sum_moveX (q := q) p (fun x => x)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hA0) hN.le
    linarith
  have c4 : (∑ v, ∑ z, h' v z) / N ^ 2 ≤ 6 * A * j + j' := by
    show (∑ v, ∑ z, h' v z) / ((q : ℝ) ^ t) ^ 2 ≤ 6 * A * (jsum q p (fun x => x) /
      ((q : ℝ) ^ t) ^ 2) + jsum' q p (fun x => x) / ((q : ℝ) ^ t) ^ 3
    have e1 : (∑ v, ∑ z, h' v z) / ((q : ℝ) ^ t) ^ 2 =
        ((q : ℝ) ^ t * ∑ v, ∑ z, h' v z) / ((q : ℝ) ^ t) ^ 3 := by
      field_simp
    have e2 : 6 * A * (jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2) +
        jsum' q p (fun x => x) / ((q : ℝ) ^ t) ^ 3 = ((q : ℝ) ^ t *
          (A * (6 * jsum q p (fun x => x))) + jsum' q p (fun x => x)) / ((q : ℝ) ^ t) ^ 3 := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hH (by positivity)
  refine ⟨?_, ?_, ?_, c4, fun δ hj hj' => ?_⟩
  · show (∑ v, ∑ z, ∑ x, p.mass x * (differenceEntropy (P v z (T v x)) -
      quotientEntropy (P v z (T v x)) ⊥)) / ((q : ℝ) ^ t) ^ 2 ≤
        6 * (jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2)
    rw [mul_div_assoc', Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => eD v z]
    exact div_le_div_of_nonneg_right hD (by positivity)
  · show (∑ v, ∑ z, ∑ x, p.mass x * quotientEntropy (P v z (T v x)) (B v z (T v x))) /
      ((q : ℝ) ^ t) ^ 2 ≤ 6 * A * (jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have s1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => eQ v z
    simp only [← Finset.mul_sum] at s1
    nlinarith [mul_le_mul_of_nonneg_left hD hA0]
  · show (∑ v, ∑ z, ∑ x, p.mass x * logSize (B v z (T v x))) / ((q : ℝ) ^ t) ^ 2 ≤
      hpar q p (fun x => x) + 6 * A * (jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2)
    have s1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => eS v z
    have s2 : ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, (ent p (fun y => form z y) +
        A * ∑ x, p.mass x *
          defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y))) =
        (q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p (fun x => x)) +
          A * ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ x, p.mass x *
            defect (push (cond p (fun y => form v y) (form v x)) (fun y => form z y)) := by
      rw [hpar_mul hq0]
      simp only [Finset.sum_add_distrib, sum_const_coef, ← Finset.mul_sum]
    have e : hpar q p (fun x => x) + 6 * A * (jsum q p (fun x => x) / ((q : ℝ) ^ t) ^ 2) =
        (((q : ℝ) ^ t) ^ 2 * hpar q p (fun x => x) + 6 * A * jsum q p (fun x => x)) /
          ((q : ℝ) ^ t) ^ 2 := by
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hD hA0]
  · have hj'0 : 0 ≤ j' := div_nonneg hJ' (pow_pos hN 3).le
    have k1 := mul_le_mul_of_nonneg_left hj hA0
    have k2 := mul_nonneg (sub_nonneg.mpr hA) (hj'0.trans hj')
    linarith

/-- Claim `fix`: `Tuple.step` with the Marton constant `A = C q^3`, together with
`ent_form_le_two` and `ent_pair_le` for the two candidate labels. -/
theorem fixClaim_verified : fixClaim := by
  obtain ⟨K, hK, hKm⟩ := marton_holds
  refine ⟨K, hK, fun q hq F _ _ hqF P => hKm q hq F hqF P, ?_⟩
  intro q t hq G _ _ hqG p η hη hη1 T N h δ
  have : NeZero q := ⟨by omega⟩
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 1 ≤ K * (q : ℝ) ^ 3 := by nlinarith
  obtain ⟨β, L, B₁, hlin, hL, hsize, hdec⟩ :=
    step hqG p (fun x => x) η (K * (q : ℝ) ^ 3) hη hη1 hA fun P => hKm q hq G hqG P
  refine ⟨fun v => ent_form_le_two hqG p (fun x => x) v, fun v z => ?_, β, L, B₁, hlin, hL,
    fun Q hQ => ?_⟩
  · have h1 := ent_pair_le p (fun y => form v y) (fun y => form z y)
    have h2 := ent_form_le_two hqG p (fun x => x) v
    have h3 := ent_form_le_two hqG p (fun x => x) z
    show ent p (fun y => (form v y, form z y)) ≤ 4 * hpar q p (fun x => x)
    linarith
  · intro h'
    have e : h' = ∑ x, p.mass x * hpar q (cond p L (L x)) (fun y i => (y i : G ⧸ B₁ (L x))) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : p.mass x = 0
        · simp [hx]
        · rw [cond_eq_of p L hx (fun y => Iff.rfl) (hQ (L x)), hpar_quot]
          rfl
    rw [e]
    exact ⟨hsize, hdec⟩

/-- The labels over the entire descent determine the final record on support. -/
theorem iterationClaim_verified : iterationClaim := by
  obtain ⟨C, hC, hM⟩ := marton_holds
  refine ⟨C, hC, hM, ?_⟩
  intro q t hq G _ _ hG p η hη hη1 T h δ
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 1 ≤ C * (q : ℝ) ^ 3 := by nlinarith
  obtain ⟨B, hB, path, hdet, hp, u, hist, hu, hstep⟩ :=
    descent_paths hq η (C * (q : ℝ) ^ 3) hη hη1 hA
    (fun F _ _ kill P => hM q hq F kill P) _ G hG p id (Nat.lt_succ_self _)
  have he : ent p path ≤ 4 * h / δ := by
    rw [mul_div_right_comm]
    exact hp
  have hδ : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ (by linarith : 0 < 100 * (C * (q : ℝ) ^ 3))]
    linarith
  refine ⟨B, hB, path, fun x y hx hy hxy => ?_, ⟨u, hist, ?_⟩, he, ?_⟩
  · exact (record_eq_iff B id x y).mp (hdet x y hx hy hxy)
  · intro i
    exact (depth_bound δ hδ u hstep i).trans_eq (congrArg ((1 - δ) ^ i * ·) hu)
  · have hrec := (ent_le_of_det p path (record B id) hdet).trans he
    simpa only [ent, record_eq_iff, id_eq] using hrec

/-- At the full subgroup the quotient law has collision entropy zero. -/
theorem collision_top (G : Type) [Fintype G] [AddCommGroup G] (p : Law G) :
    collision p ⊤ = 0 := by
  simp [collision, cosetMass, p.total, bits]

end ApproximateDuality.Tuple
