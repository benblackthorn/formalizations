module

public import WalshRank

/-! # Singleton isolation by independent random subsets -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

private def bitMass (p : ℝ) (z : Bool) : ℝ := if z then p else 1 - p

/-- Product mass of a bit string with common success probability `p`. -/
private def bernoulliMass {ι : Type} [Fintype ι] (p : ℝ) (w : ι → Bool) : ℝ :=
  ∏ i, bitMass p (w i)

/-- Product masses are nonnegative on the closed probability interval. -/
private theorem bernoulli_mass_nonneg {ι : Type} [Fintype ι] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (w : ι → Bool) : 0 ≤ bernoulliMass p w := by
  apply Finset.prod_nonneg
  intro i _
  cases w i <;> simp [bitMass, hp, sub_nonneg.mpr hp']

private lemma sum_bit_mass (q : ℝ) : (∑ b, bitMass q b) = 1 := by
  rw [Fintype.sum_bool]
  simp [bitMass]

private lemma sum_bernoulli_mass {α : Type} [Fintype α] [DecidableEq α] (q : ℝ) :
    (∑ x : α → Bool, bernoulliMass q x) = 1 := by
  simp only [bernoulliMass, ← Fintype.prod_sum]
  simp only [sum_bit_mass, Finset.prod_const_one]

private def selected {α : Type} [Fintype α] (x : α → Bool) : Finset α :=
  Finset.univ.filter fun j => x j = true

private def eventWeight (P : Prop) (w : ℝ) : ℝ :=
  if P then w else 0

private lemma sum_product_event {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (w : ι → β → ℝ) (P : ι → β → Prop) :
    (∑ x : ι → β, eventWeight (∀ j, P j (x j)) (∏ j, w j (x j))) =
      ∏ j, ∑ b, eventWeight (P j b) (w j b) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [eventWeight, Fintype.prod_ite_zero]
  by_cases h : ∀ j, P j (x j) <;> simp [h]

private lemma singleton_weight {α : Type} [Fintype α] [DecidableEq α]
    (q : ℝ) (A : Finset α) {a : α} (ha : a ∈ A) :
    (∑ x : α → Bool, eventWeight (selected x ∩ A = {a}) (bernoulliMass q x)) =
      q * (1 - q) ^ (A.card - 1) := by
  let onlyMark : α → Bool → Prop := fun j b => j ∈ A → (b = true ↔ j = a)
  have hEvent (x : α → Bool) :
      selected x ∩ A = {a} ↔ ∀ j, onlyMark j (x j) := by
    simp only [Finset.ext_iff, Finset.mem_inter, selected, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, onlyMark]
    constructor
    · intro h j hj
      simpa [hj] using h j
    · intro h j
      by_cases hj : j ∈ A
      · simpa [hj] using h j hj
      · have hne : j ≠ a := fun e => hj (e.symm ▸ ha)
        simp [hj, hne]
  simp_rw [hEvent, bernoulliMass]
  rw [sum_product_event (fun _ => bitMass q) onlyMark]
  have hfactor (j : α) :
      (∑ b : Bool, eventWeight (onlyMark j b) (bitMass q b)) =
        if j ∈ A then (if j = a then q else 1 - q) else 1 := by
    by_cases hja : j = a
    · subst j
      simp [onlyMark, eventWeight, bitMass, ha]
    · by_cases hj : j ∈ A <;> simp [onlyMark, eventWeight, bitMass, hj, hja]
  simp_rw [hfactor]
  rw [Fintype.prod_ite_mem, ← Finset.mul_prod_erase _ _ ha, ite_eq_left rfl]
  congr 1
  calc
    _ = ∏ j ∈ A.erase a, (1 - q) :=
      Finset.prod_congr rfl fun _ hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem ha]

private lemma success_weight {α : Type} [Fintype α] [DecidableEq α] (q : ℝ) (A : Finset α) :
    (∑ x : α → Bool, eventWeight ((selected x ∩ A).card = 1) (bernoulliMass q x)) =
      (A.card : ℝ) * (q * (1 - q) ^ (A.card - 1)) := by
  calc
    _ = ∑ x : α → Bool, ∑ a ∈ A, eventWeight (selected x ∩ A = {a}) (bernoulliMass q x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : (selected x ∩ A).card = 1
      · obtain ⟨a, hset⟩ := Finset.card_eq_one.mp h
        have ha : a ∈ A := (Finset.mem_inter.mp (show a ∈ selected x ∩ A by simp [hset])).2
        simp [eventWeight, hset, Finset.sum_ite_eq, ha]
      · rw [show eventWeight ((selected x ∩ A).card = 1) (bernoulliMass q x) = 0 by
          simp [eventWeight, h], Finset.sum_eq_zero]
        intro a _
        have hne : selected x ∩ A ≠ {a} := fun he => h (by simp [he])
        simp [eventWeight, hne]
    _ = _ := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _a ∈ A, q * (1 - q) ^ (A.card - 1) :=
          Finset.sum_congr rfl fun _ ha => singleton_weight q A ha
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma failure_weight_le {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hlo : (1 / 4 : ℝ) ≤ A.card * q) (hhi : A.card * q ≤ (1 / 2 : ℝ)) :
    (∑ x : α → Bool, eventWeight ((selected x ∩ A).card ≠ 1) (bernoulliMass q x)) ≤
      7 / 8 := by
  have hsplit :
      (∑ x : α → Bool, eventWeight ((selected x ∩ A).card = 1) (bernoulliMass q x)) +
        (∑ x : α → Bool, eventWeight ((selected x ∩ A).card ≠ 1) (bernoulliMass q x)) =
      1 := by
    rw [← Finset.sum_add_distrib, ← sum_bernoulli_mass (α := α) q]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : (selected x ∩ A).card = 1 <;> simp [eventWeight, h]
  have hpred : ((A.card - 1 : ℕ) : ℝ) ≤ A.card := by
    exact_mod_cast Nat.sub_le A.card 1
  have hpow : (1 / 2 : ℝ) ≤ (1 - q) ^ (A.card - 1) := by
    calc
      _ ≤ 1 + ((A.card - 1 : ℕ) : ℝ) * (-q) := by
        linarith [mul_le_mul_of_nonneg_right hpred hq]
      _ ≤ (1 + (-q)) ^ (A.card - 1) := by
        exact one_add_mul_le_pow (by linarith) _
      _ = _ := by rw [sub_eq_add_neg]
  have hsuccess : (1 / 8 : ℝ) ≤ A.card * (q * (1 - q) ^ (A.card - 1)) := by
    rw [← mul_assoc]
    calc
      _ = (1 / 4 : ℝ) * (1 / 2) := by norm_num
      _ ≤ (A.card * q) * (1 / 2) :=
        mul_le_mul_of_nonneg_right hlo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hq)
  rw [success_weight] at hsplit
  linarith

private def rate (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ (i + 1)

private lemma rate_nonneg (i : ℕ) : 0 ≤ rate i := by
  unfold rate
  positivity

private lemma rate_le_one (i : ℕ) : rate i ≤ 1 := by
  unfold rate
  apply (div_le_iff₀ (by positivity)).2
  simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i + 1))

private lemma exists_scale {a L : ℕ} (ha : 0 < a) (h : a ≤ 2 ^ L) :
    ∃ i : Fin (L + 1), (1 / 4 : ℝ) ≤ a * rate i.val ∧ a * rate i.val ≤ 1 / 2 := by
  let k := Nat.clog 2 a
  have hk : k ≤ L := Nat.clog_le_of_le_pow h
  have hu : a ≤ 2 ^ k := Nat.le_pow_clog (by decide) a
  have hl : 2 ^ k ≤ 2 * a := by
    by_cases ha1 : a = 1
    · simp [k, ha1]
    have ha' : 1 < a := by omega
    have hpos : 0 < k := Nat.clog_pos (by decide) ha'
    have hpred : 2 ^ (k - 1) < a := Nat.pow_pred_clog_lt_self 2 ha'
    calc
      2 ^ k = 2 ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      _ ≤ 2 * a := by omega
  refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  have hu' : (a : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hu
  have hl' : (2 : ℝ) ^ k ≤ 2 * (a : ℝ) := by exact_mod_cast hl
  change (1 / 4 : ℝ) ≤ a * rate k ∧ a * rate k ≤ 1 / 2
  simp only [rate, mul_one_div, pow_succ]
  have hp : 0 < (2 : ℝ) ^ k * 2 := by positivity
  exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith)⟩

/-- For `L ≥ 1` and `m ≤ 2^L`, a random list of `32 * L` subsets of `Fin m`
isolates any fixed nonempty marked set with failure probability at most `1 / 8`. -/
theorem isolation : Isolation := by
  intro m L hL hm
  let ι := Fin (L + 1) × Fin 16
  let Ω := ι → Fin m → Bool
  let w : ι → (Fin m → Bool) → ℝ := fun j => bernoulliMass (rate j.1.val)
  let p : Ω → ℝ := fun ω => ∏ j, w j (ω j)
  have hp (ω : Ω) : 0 ≤ p ω := by
    apply Finset.prod_nonneg
    intro j _
    exact bernoulli_mass_nonneg (rate_nonneg j.1.val) (rate_le_one j.1.val) (ω j)
  have hslots : (L + 1) * 16 ≤ 32 * L := by omega
  let s : Ω → Fin (32 * L) → Finset (Fin m) := fun ω j =>
    if hj : j.val < (L + 1) * 16 then selected (ω (finProdFinEquiv.symm ⟨j.val, hj⟩))
    else ∅
  have hs (ω : Ω) (j : ι) :
      s ω (Fin.castLE hslots (finProdFinEquiv j)) = selected (ω j) := by
    have hj : (Fin.castLE hslots (finProdFinEquiv j)).val < (L + 1) * 16 :=
      (finProdFinEquiv j).isLt
    dsimp only [s]
    rw [dite_eq_left hj]
    change selected (ω (finProdFinEquiv.symm (finProdFinEquiv j))) = selected (ω j)
    rw [Equiv.symm_apply_apply]
  refine ⟨Ω, inferInstance, p, s, hp, ?_, ?_⟩
  · change (∑ ω : Ω, ∏ j, w j (ω j)) = 1
    rw [← Fintype.prod_sum]
    have hw (j : ι) : (∑ x, w j x) = 1 := sum_bernoulli_mass (rate j.1.val)
    simp only [hw, Finset.prod_const_one]
  intro A hA
  have hcard : A.card ≤ 2 ^ L := by
    apply le_trans _ hm
    simpa using A.card_le_univ
  obtain ⟨i, hlo, hhi⟩ := exists_scale (Finset.card_pos.mpr hA) hcard
  let fails : ι → (Fin m → Bool) → Prop :=
    fun j x => j.1 = i → (selected x ∩ A).card ≠ 1
  let miss : ℝ :=
    ∑ x : Fin m → Bool,
      eventWeight ((selected x ∩ A).card ≠ 1) (bernoulliMass (rate i.val) x)
  have hmiss : miss ≤ 7 / 8 :=
    failure_weight_le A (rate_nonneg i.val) (rate_le_one i.val) hlo hhi
  have hmiss_nonneg : 0 ≤ miss := by
    apply Finset.sum_nonneg
    intro x _
    unfold eventWeight
    split
    · exact bernoulli_mass_nonneg (rate_nonneg i.val) (rate_le_one i.val) x
    · exact le_rfl
  calc
    _ ≤ ∑ ω : Ω, eventWeight (∀ j, fails j (ω j)) (p ω) := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases hh : hit (s ω) A
      · by_cases hf : ∀ j, fails j (ω j) <;> simp [eventWeight, hh, hf, hp]
      · have hf (j : ι) : fails j (ω j) := by
          intro _ hsingle
          apply hh
          refine ⟨Fin.castLE hslots (finProdFinEquiv j), ?_⟩
          rwa [hs]
        simp [eventWeight, hh, hf]
    _ = ∏ j, ∑ x, eventWeight (fails j x) (w j x) := sum_product_event w fails
    _ = miss ^ 16 := by
      rw [Fintype.prod_prod_type]
      have hscale (j : Fin (L + 1)) :
          (∏ r : Fin 16, ∑ x, eventWeight (fails (j, r) x) (w (j, r) x)) =
            if j = i then miss ^ 16 else 1 := by
        by_cases hji : j = i
        · subst j
          simp [fails, w, miss]
        · simp [fails, w, hji, eventWeight, sum_bernoulli_mass]
      simp_rw [hscale]
      simp
    _ ≤ (7 / 8 : ℝ) ^ 16 := pow_le_pow_left₀ hmiss_nonneg hmiss _
    _ ≤ 1 / 8 := by norm_num

end WalshRank.Gates
