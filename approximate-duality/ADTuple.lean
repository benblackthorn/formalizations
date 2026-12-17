module

public import ADTupleStep
import ADMarton

/-! A path is recorded by its fibre, so its range is independent of the successive quotients. -/

public section
noncomputable section
namespace ApproximateDuality
namespace Tuple
open Classical
variable {Ω : Type} [Fintype Ω]

/-- Mean entropy parameters at successive depths decay geometrically. The input
inequality follows by weighting the conditional step at every node at the current depth. -/
theorem depth_bound (δ : ℝ) (hδ : δ ≤ 1) (u : ℕ → ℝ)
    (h : ∀ i, u (i + 1) ≤ (1 - δ) * u i) (i : ℕ) :
    u i ≤ (1 - δ) ^ i * u 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (h i).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ))

/-- Each node contributes its label and the entire path below it. Equality of the
resulting paths determines the lifted subgroup and all the final cosets. -/
theorem descent_paths {t q : ℕ} (hq2 : 2 ≤ q) (η A : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 1 ≤ A)
    (hM : ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ g : G, q • g = 0) →
      ∀ P : Law G, ∃ H : AddSubgroup G, quotientEntropy P H ≤ A * defect P ∧
        logSize H ≤ quotientEntropy P ⊥ + A * defect P) (n : ℕ) :
    ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ g : G, q • g = 0) →
    ∀ (p : Law Ω) (Y : Ω → Fin t → G), weight p G < n →
    ∃ B : Ω → AddSubgroup G, ∑ x, p.mass x * logSize (B x) ≤ (1 + η) * hpar q p Y ∧
      ∃ tracePath : Ω → Ω → Prop,
        (∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → tracePath x = tracePath y →
          record B Y x = record B Y y) ∧
        ent p tracePath ≤ 4 / (η / (100 * A)) * hpar q p Y ∧
        ∃ u, History q p Y B tracePath u ∧ u 0 = hpar q p Y ∧
          ∀ i, u (i + 1) ≤ (1 - η / (100 * A)) * u i := by
  have : NeZero q := ⟨by omega⟩
  have hδ : 0 < η / (100 * A) := div_pos hη (by linarith)
  induction n with
  | zero => intro G _ _ _ p Y h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro G _ _ hqG p Y hn
  rcases (hpar_nonneg (q := q) p Y).lt_or_eq with hpos | hzero
  · obtain ⟨β, L, B₁, hlin, hL, hsize, hdec⟩ := step hqG p Y η A hη hη1 hA (hM G hqG)
    have hq' : ∀ ℓ, ∀ g : G ⧸ B₁ ℓ, q • g = 0 := fun ℓ g =>
      QuotientAddGroup.induction_on g fun a => by
        rw [← QuotientAddGroup.mk_nsmul, hqG, QuotientAddGroup.mk_zero]
    have hmeas : ∀ ℓ, (∃ x, p.mass x ≠ 0 ∧ L x = ℓ) →
        weight (cond p L ℓ) (G ⧸ B₁ ℓ) < n := fun ℓ hℓ => by
      refine lt_of_lt_of_le (weight_lt p L ℓ (B₁ ℓ) hℓ fun hall hbot => ?_)
        (Nat.lt_succ_iff.mp hn)
      have e : ∀ x, p.mass x * hpar q (cond p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) =
          p.mass x * hpar q p Y := fun x => by
        by_cases hx : p.mass x = 0
        · simp [hx]
        rw [hall x hx, hbot, cond_eq_self p L ℓ hall, hpar_mk_bot]
      rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul, p.total, one_mul] at hdec
      nlinarith
    let child : (ℓ : β) → Ω → AddSubgroup (G ⧸ B₁ ℓ) := fun ℓ =>
      if h : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ then Classical.choose (ih (G ⧸ B₁ ℓ) (hq' ℓ)
        (cond p L ℓ) (fun y i => (Y y i : G ⧸ B₁ ℓ)) (hmeas ℓ h)) else fun _ => ⊤
    have aux (ℓ : β) (h : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ) :=
      Classical.choose_spec (ih (G ⧸ B₁ ℓ) (hq' ℓ) (cond p L ℓ)
        (fun y i => (Y y i : G ⧸ B₁ ℓ)) (hmeas ℓ h))
    let tail (ℓ : β) : Ω → Ω → Prop :=
      if h : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ then (aux ℓ h).2.choose else fun _ _ => False
    have hchild (x : Ω) (hx : p.mass x ≠ 0) :
        ∑ y, (cond p L (L x)).mass y * logSize (child (L x) y) ≤
          (1 + η) * hpar q (cond p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) ∧
        (∀ a b, (cond p L (L x)).mass a ≠ 0 → (cond p L (L x)).mass b ≠ 0 →
          tail (L x) a = tail (L x) b →
          record (child (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) a =
          record (child (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) b) ∧
        ent (cond p L (L x)) (tail (L x)) ≤
          4 / (η / (100 * A)) * hpar q (cond p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) := by
      have h : ∃ x', p.mass x' ≠ 0 ∧ L x' = L x := ⟨x, hx, rfl⟩
      simp only [child, tail, h, ↓reduceDIte]
      exact ⟨(aux (L x) h).1, (aux (L x) h).2.choose_spec.1,
        (aux (L x) h).2.choose_spec.2.1⟩
    obtain ⟨B, hB⟩ : ∃ B : Ω → AddSubgroup G,
        B = fun x => (child (L x) x).comap (QuotientAddGroup.mk' (B₁ (L x))) := ⟨_, rfl⟩
    refine ⟨B, ?_, ?_⟩
    · simp only [hB, logSize_comap, mul_add, Finset.sum_add_distrib]
      rw [← tower p L (fun ℓ y => logSize (child ℓ y))]
      have : ∑ x, p.mass x * ∑ y, (cond p L (L x)).mass y * logSize (child (L x) y) ≤
          (1 + η) * ∑ x, p.mass x *
            hpar q (cond p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : p.mass x = 0
        · simp [hx]
        have := mul_le_mul_of_nonneg_left (hchild x hx).1 (p.nonneg x)
        linarith
      linarith
    · let rest (x : Ω) := tail (L x) x
      let label (x : Ω) := (L x, rest x)
      let path (x y : Ω) := label x = label y
      have same (x y : Ω) : path x = path y ↔ label x = label y := by
        constructor
        · intro he
          have : path x y := by rw [he]
          exact this
        · intro he
          funext z
          exact propext (by unfold path; rw [he])
      refine ⟨path, ?_, ?_, ?_⟩
      · intro x y hx hy he
        obtain ⟨hl, ht⟩ := Prod.mk.inj ((same x y).mp he)
        change L x = L y at hl
        have hx' := prob_pos p L hx
        have ha : (cond p L (L x)).mass x ≠ 0 := by
          rw [cond_mass p L hx', ite_eq_left rfl]
          exact div_ne_zero hx hx'.ne'
        have hb : (cond p L (L x)).mass y ≠ 0 := by
          rw [cond_mass p L hx', ite_eq_left hl]
          exact div_ne_zero hy hx'.ne'
        dsimp only [rest] at ht
        rw [← hl] at ht
        have heq := (hchild x hx).2.1 x y ha hb ht
        rw [← record_comap, record_eq_iff] at heq
        rw [record_eq_iff]
        simp only [hB]
        rw [← hl]
        exact heq
      case refine_3 =>
        let u (ℓ : β) : ℕ → ℝ :=
          if h : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ then
            (aux ℓ h).2.choose_spec.2.2.choose else fun _ => 0
        have hu (ℓ : β) (h : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ) :
            History q (cond p L ℓ) (fun y i => (Y y i : G ⧸ B₁ ℓ)) (child ℓ) (tail ℓ) (u ℓ) ∧
            u ℓ 0 = hpar q (cond p L ℓ) (fun y i => (Y y i : G ⧸ B₁ ℓ)) ∧
            ∀ i, u ℓ (i + 1) ≤ (1 - η / (100 * A)) * u ℓ i := by
          simp only [child, tail, u, h, ↓reduceDIte]
          exact (aux ℓ h).2.choose_spec.2.2.choose_spec
        subst B
        refine ⟨_, History.branch p Y L B₁ (cond p L) child tail u hlin
          (fun _ h => cond_mass p L h) (fun ℓ h => (hu ℓ h).1), rfl, ?_⟩
        intro i
        cases i with
        | zero =>
          change ∑ x, p.mass x * u (L x) 0 ≤ (1 - η / (100 * A)) * hpar q p Y
          apply le_trans _ hdec
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : p.mass x = 0
          · simp [hx]
          exact le_of_eq (congrArg (p.mass x * ·) (hu (L x) ⟨x, hx, rfl⟩).2.1)
        | succ j =>
          change ∑ x, p.mass x * u (L x) (j + 1) ≤
            (1 - η / (100 * A)) * ∑ x, p.mass x * u (L x) j
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : p.mass x = 0
          · simp [hx]
          rw [mul_left_comm (1 - _)]
          exact mul_le_mul_of_nonneg_left ((hu (L x) ⟨x, hx, rfl⟩).2.2 j) (p.nonneg x)
      rw [ent_congr p path label (fun x y _ _ => same x y)]
      have h1 : ent p label = ent p L + ∑ x, p.mass x * ent (cond p L (L x)) rest :=
        chain p L rest
      have h2 : ∑ x, p.mass x * ent (cond p L (L x)) rest ≤
          4 / (η / (100 * A)) * ∑ x, p.mass x *
            hpar q (cond p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : p.mass x = 0
        · simp [hx]
        rw [ent_congr _ rest (tail (L x)) (fun y y' hy hy' => by
          dsimp only [rest]
          rw [← cond_supp p L (prob_pos p L hx) hy, ← cond_supp p L (prob_pos p L hx) hy'])]
        have := mul_le_mul_of_nonneg_left (hchild x hx).2.2 (p.nonneg x)
        linarith
      have h3 := mul_le_mul_of_nonneg_left hdec (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ.le)
      have h4 : 4 / (η / (100 * A)) * ((1 - η / (100 * A)) * hpar q p Y) =
          (4 / (η / (100 * A)) - 4) * hpar q p Y := by
        field_simp
      linarith
  · have hz : ∀ z : Fin t → Fin q, ent p (fun x => form z (Y x)) = 0 := by
      have hs := hpar_mul (Nat.pos_of_ne_zero (NeZero.ne q)) p Y
      rw [← hzero, mul_zero] at hs
      exact fun z => (Finset.sum_eq_zero_iff_of_nonneg fun z _ => ent_nonneg _ _).mp hs.symm z
        (Finset.mem_univ z)
    have hc : ∀ i x y, p.mass x ≠ 0 → p.mass y ≠ 0 → Y x i = Y y i := fun i => by
      have := hz (fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      simp only [form_single hq2] at this
      exact const_of_ent_eq_zero p _ this
    refine ⟨fun _ => ⊥, by simp [logSize_bot, ← hzero], fun _ _ => True, ?_, ?_, ?_⟩
    · intro x y hx hy _
      exact (record_eq_iff (fun _ => (⊥ : AddSubgroup G)) Y x y).mpr
        ⟨rfl, fun i => by rw [hc i x y hx hy, sub_self]; exact zero_mem _⟩
    · rw [ent_eq_zero_of_const p _ (fun _ _ _ _ => rfl), ← hzero, mul_zero]
    · exact ⟨_, History.leaf p Y hzero.symm, hzero, fun _ => by simp⟩

/-- The descent: Theorem 2.1 for a tuple with values in any finite group killed by `q`,
by strong induction on `weight`. Children live in quotients and their subgroups lift. -/
theorem descent {t q : ℕ} (hq2 : 2 ≤ q) (η A : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 1 ≤ A)
    (hM : ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ g : G, q • g = 0) →
      ∀ P : Law G, ∃ H : AddSubgroup G, quotientEntropy P H ≤ A * defect P ∧
        logSize H ≤ quotientEntropy P ⊥ + A * defect P) (n : ℕ) :
    ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ g : G, q • g = 0) →
    ∀ (p : Law Ω) (Y : Ω → Fin t → G), weight p G < n →
    ∃ B : Ω → AddSubgroup G, ∑ x, p.mass x * logSize (B x) ≤ (1 + η) * hpar q p Y ∧
      ent p (record B Y) ≤ 4 / (η / (100 * A)) * hpar q p Y := by
  intro G _ _ hG p Y hn
  obtain ⟨B, hB, path, hdet, hp, _⟩ := descent_paths hq2 η A hη hη1 hA hM n G hG p Y hn
  exact ⟨B, hB, (ent_le_of_det p path (record B Y) hdet).trans hp⟩

end Tuple

/-- Theorem 2.1 (`thm:tuple`), using the entropy estimate (2.1). -/
theorem compression_of_descent
    (descend : ∀ {t q : ℕ}, 2 ≤ q → ∀ η A : ℝ, 0 < η → η ≤ 1 → 1 ≤ A →
      (∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ g : G, q • g = 0) →
        ∀ P : Law G, ∃ H : AddSubgroup G, quotientEntropy P H ≤ A * Tuple.defect P ∧
          logSize H ≤ quotientEntropy P ⊥ + A * Tuple.defect P) →
      ∀ (F : Type) [Fintype F] [AddCommGroup F], (∀ x : F, q • x = 0) →
      ∀ p : Law (Fin t → F), ∃ B : (Fin t → F) → AddSubgroup F,
        ∑ x, p.mass x * logSize (B x) ≤ (1 + η) * Tuple.hpar q p id ∧
        Tuple.ent p (Tuple.record B id) ≤ 4 / (η / (100 * A)) * Tuple.hpar q p id) :
    compression := by
  obtain ⟨K, hK, hKm⟩ := marton_holds
  refine ⟨400 * K, by linarith, ?_⟩
  intro q t hq _ F _ _ hqF p η hη hη1 form h
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 1 ≤ K * (q : ℝ) ^ 3 := by nlinarith
  obtain ⟨B, hB1, hB2⟩ := descend hq η (K * (q : ℝ) ^ 3) hη hη1 hA
    (fun G _ _ hqG P => hKm q hq G hqG P) F hqF p
  have hh : Tuple.hpar q p id = h := rfl
  have hr : recordEntropy p (fun x y => B x = B y ∧ ∀ i, x i - y i ∈ B x) =
      Tuple.ent p (Tuple.record B (fun x => x)) := by
    simp only [Tuple.ent, Tuple.record_eq_iff]
  refine ⟨B, hh ▸ hB1, ?_⟩
  rw [hr]
  refine hB2.trans (le_of_eq ?_)
  rw [hh]
  have : K * (q : ℝ) ^ 3 ≠ 0 := by positivity
  field_simp
  ring

/-- Apply the finite descent to the identity tuple. -/
theorem compression_holds : compression :=
  compression_of_descent fun hq η A hη hη1 hA hM F _ _ hF p =>
    Tuple.descent hq η A hη hη1 hA hM _ F hF p id (Nat.lt_succ_self _)

end ApproximateDuality
