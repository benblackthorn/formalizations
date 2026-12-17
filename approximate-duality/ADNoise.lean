module

public import ADMixLower
import Mathlib.Algebra.BigOperators.Field

/-! # Using part of the sum as noise (Section 4)

Shannon entropy of random variables on finite probability spaces, independent
addition, the dilate inequality, the digit decomposition with conditional
noise, monotonicity of collision entropy of repeated sums and the scale
argument of Lemma `lem:nine`. All logarithms are in bits. -/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

theorem bits_le_sub_one {x : ℝ} (hx : 0 < x) : bits x ≤ (x - 1) / Real.log 2 :=
  div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hx) log_two_pos'.le

/-! ## Entropy of random variables on a finite probability space -/

section Entropy

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
variable {α β γ δ : Type}

/-- Mass of the class of `ω` under the random variable `X`. -/
@[expose] def atom (p : Law Ω) (X : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if X ω = X ω' then p.mass ω' else 0

/-- Shannon entropy in bits of a random variable `X` on the finite space `(Ω, p)`. -/
@[expose] def ent (p : Law Ω) (X : Ω → α) : ℝ :=
  -∑ ω, p.mass ω * bits (atom p X ω)

/-- The entropy of a random variable is the record entropy of its level sets. -/
theorem ent_eq_recordEntropy (p : Law Ω) (X : Ω → α) :
    ent p X = recordEntropy p (fun x y => X x = X y) := rfl

theorem atom_nonneg (p : Law Ω) (X : Ω → α) (ω : Ω) : 0 ≤ atom p X ω :=
  Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [p.nonneg]

theorem le_atom (p : Law Ω) (X : Ω → α) (ω : Ω) : p.mass ω ≤ atom p X ω := by
  have h := Finset.single_le_sum (f := fun ω' => if X ω = X ω' then p.mass ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [p.nonneg]) (Finset.mem_univ ω)
  simpa [atom] using h

theorem atom_pos (p : Law Ω) (X : Ω → α) {ω : Ω} (h : 0 < p.mass ω) : 0 < atom p X ω :=
  lt_of_lt_of_le h (le_atom p X ω)

theorem atom_eq_of_eq (p : Law Ω) (X : Ω → α) {ω ω' : Ω} (h : X ω = X ω') :
    atom p X ω = atom p X ω' := by
  unfold atom; rw [h]

/-- Mass that the weight `q` gives to the level set `{Y = a}`. -/
@[expose] def pmass (q : Ω' → ℝ) (Y : Ω' → α) (a : α) : ℝ :=
  ∑ ω', if Y ω' = a then q ω' else 0

theorem atom_mono_supp (p : Law Ω) (X : Ω → α) (Y : Ω → β) (ω : Ω)
    (h : ∀ ω', 0 < p.mass ω' → X ω = X ω' → Y ω = Y ω') : atom p X ω ≤ atom p Y ω :=
  Finset.sum_le_sum fun ω' _ => by
    rcases (p.nonneg ω').lt_or_eq with hp | hp
    · by_cases hx : X ω = X ω'
      · rw [ite_eq_left hx, ite_eq_left (h ω' hp hx)]
      · rw [ite_eq_right hx]; split_ifs <;> simp [p.nonneg]
    · rw [← hp]; split_ifs <;> simp

/-- A function of a random variable on the support has at most its entropy. -/
theorem ent_le_of_det_supp (p : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', 0 < p.mass ω → 0 < p.mass ω' → X ω = X ω' → Y ω = Y ω') :
    ent p Y ≤ ent p X := by
  unfold ent; rw [neg_le_neg_iff]
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (p.nonneg ω).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (bits_le_bits (atom_pos p X hp)
      (atom_mono_supp p X Y ω fun ω' hp' e => h ω ω' hp hp' e)) (p.nonneg ω)
  · simp [← hp]

/-- Random variables with the same level sets on the support have the same entropy. -/
theorem ent_congr_supp (p : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', 0 < p.mass ω → 0 < p.mass ω' → (X ω = X ω' ↔ Y ω = Y ω')) :
    ent p X = ent p Y :=
  le_antisymm (ent_le_of_det_supp p Y X fun ω ω' h1 h2 e => (h ω ω' h1 h2).2 e)
    (ent_le_of_det_supp p X Y fun ω ω' h1 h2 e => (h ω ω' h1 h2).1 e)

/-- A function of a random variable has at most its entropy. -/
theorem ent_le_of_det (p : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' → Y ω = Y ω') : ent p Y ≤ ent p X :=
  ent_le_of_det_supp p X Y fun ω ω' _ _ => h ω ω'

/-- Random variables with the same level sets have the same entropy. -/
theorem ent_congr (p : Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') : ent p X = ent p Y :=
  ent_congr_supp p X Y fun ω ω' _ _ => h ω ω'

theorem ent_const (p : Law Ω) (c : α) : ent p (fun _ => c) = 0 := by
  have h : ∀ ω, atom p (fun _ => c) ω = 1 := fun ω => by simp [atom, p.total]
  simp [ent, h, bits_one]

/-- Each class of positive mass contributes total weight one. -/
theorem sum_div_atom_le (p : Law Ω) (X : Ω → α) (a : α) :
    ∑ ω, (if X ω = a then p.mass ω / atom p X ω else 0) ≤ 1 := by
  have h : ∀ ω, (if X ω = a then p.mass ω / atom p X ω else 0) =
      (if X ω = a then p.mass ω else 0) / ∑ ω', (if X ω' = a then p.mass ω' else 0) := by
    intro ω
    by_cases hω : X ω = a
    · rw [ite_eq_left hω, ite_eq_left hω]
      congr 1
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h' : X ω' = a
      · simp [hω, h']
      · simp [hω, h', Ne.symm h']
    · simp [hω]
  rw [Finset.sum_congr rfl fun ω _ => h ω, ← Finset.sum_div]
  exact div_self_le_one _

/-- Gibbs' inequality: entropy is at most the cross entropy against the pushforward
of any sub-probability weight `q` along `Y`. -/
theorem ent_le_cross (p : Law Ω) (X : Ω → α) (q : Ω' → ℝ) (Y : Ω' → α)
    (hq : ∀ ω', 0 ≤ q ω') (hq1 : ∑ ω', q ω' ≤ 1)
    (hpos : ∀ ω, 0 < p.mass ω → 0 < pmass q Y (X ω)) :
    ent p X ≤ -∑ ω, p.mass ω * bits (pmass q Y (X ω)) := by
  set Q : Ω → ℝ := fun ω => pmass q Y (X ω) with hQdef
  have key : ∀ ω, p.mass ω * bits (Q ω) - p.mass ω * bits (atom p X ω) ≤
      (p.mass ω * Q ω / atom p X ω - p.mass ω) / Real.log 2 := by
    intro ω
    rcases (p.nonneg ω).lt_or_eq with hp | hp
    · have ha := atom_pos p X hp
      have hQ := hpos ω hp
      rw [← mul_sub, ← bits_div hQ ha]
      calc p.mass ω * bits (Q ω / atom p X ω)
          ≤ p.mass ω * ((Q ω / atom p X ω - 1) / Real.log 2) :=
            mul_le_mul_of_nonneg_left (bits_le_sub_one (div_pos hQ ha)) hp.le
        _ = (p.mass ω * Q ω / atom p X ω - p.mass ω) / Real.log 2 := by ring
    · rw [← hp]; simp
  have hsum : ∑ ω, p.mass ω * Q ω / atom p X ω ≤ 1 := by
    have e1 : ∀ ω, p.mass ω * Q ω / atom p X ω =
        ∑ ω', (if X ω = Y ω' then q ω' * (p.mass ω / atom p X ω) else 0) := by
      intro ω
      rw [hQdef]
      dsimp only
      rw [pmass, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases h : Y ω' = X ω
      · rw [ite_eq_left h, ite_eq_left h.symm]; ring
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
    rw [Finset.sum_congr rfl fun ω _ => e1 ω, Finset.sum_comm]
    refine (Finset.sum_le_sum fun ω' _ => ?_).trans hq1
    calc ∑ ω, (if X ω = Y ω' then q ω' * (p.mass ω / atom p X ω) else 0)
        = q ω' * ∑ ω, (if X ω = Y ω' then p.mass ω / atom p X ω else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
      _ ≤ q ω' * 1 := mul_le_mul_of_nonneg_left (sum_div_atom_le p X (Y ω')) (hq ω')
      _ = q ω' := mul_one _
  have hle : ∑ ω, (p.mass ω * bits (Q ω) - p.mass ω * bits (atom p X ω)) ≤ 0 := by
    calc ∑ ω, (p.mass ω * bits (Q ω) - p.mass ω * bits (atom p X ω))
        ≤ ∑ ω, (p.mass ω * Q ω / atom p X ω - p.mass ω) / Real.log 2 :=
          Finset.sum_le_sum fun ω _ => key ω
      _ = (∑ ω, p.mass ω * Q ω / atom p X ω - 1) / Real.log 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, p.total]
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) log_two_pos'.le
  rw [Finset.sum_sub_distrib] at hle
  unfold ent
  linarith

/-- Submodularity of entropy, `I(A;B|C) ≥ 0`. -/
theorem ent_submod (p : Law Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ent p (fun ω => (A ω, B ω, C ω)) + ent p C ≤
      ent p (fun ω => (A ω, C ω)) + ent p (fun ω => (B ω, C ω)) := by
  obtain ⟨c, hc⟩ : ∃ c : Ω → ℝ, c = atom p C := ⟨_, rfl⟩
  have hcc : ∀ ω ω', C ω = C ω' → c ω' = c ω := fun ω ω' h => by
    rw [hc]; exact (atom_eq_of_eq p C h).symm
  have hcpos : ∀ ω, 0 < p.mass ω → 0 < c ω := fun ω hp => by rw [hc]; exact atom_pos p C hp
  let q : Ω × Ω → ℝ := fun w =>
    if C w.1 = C w.2 then p.mass w.1 * p.mass w.2 / c w.1 else 0
  let Y : Ω × Ω → α × β × γ := fun w => (A w.1, B w.2, C w.1)
  have hq : ∀ w, 0 ≤ q w := fun w => by
    simp only [q]; split_ifs
    · exact div_nonneg (mul_nonneg (p.nonneg _) (p.nonneg _)) (by rw [hc]; exact atom_nonneg p C _)
    · exact le_rfl
  have hq1 : ∑ w, q w ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ w1, ∑ w2, q (w1, w2)
        = ∑ w1, p.mass w1 / c w1 * ∑ w2, (if C w1 = C w2 then p.mass w2 else 0) := by
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w2 _ => ?_
          simp only [q]
          split_ifs <;> ring
      _ ≤ ∑ w1, p.mass w1 := Finset.sum_le_sum fun w1 _ => by
          change p.mass w1 / c w1 * atom p C w1 ≤ p.mass w1
          rw [← hc]
          rcases (p.nonneg w1).lt_or_eq with h | h
          · rw [div_mul_cancel₀ _ (hcpos w1 h).ne']
          · rw [← h]; simp
      _ = 1 := p.total
  have hQ : ∀ ω, pmass q Y (A ω, B ω, C ω) =
      atom p (fun ω => (A ω, C ω)) ω * atom p (fun ω => (B ω, C ω)) ω / c ω := by
    intro ω
    rw [pmass, Fintype.sum_prod_type]
    simp only [atom, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
    simp only [Y, q, Prod.mk.injEq]
    by_cases hL : A ω = A w1 ∧ C ω = C w1
    · by_cases hR : B ω = B w2 ∧ C ω = C w2
      · have e1 : A w1 = A ω ∧ B w2 = B ω ∧ C w1 = C ω := ⟨hL.1.symm, hR.1.symm, hL.2.symm⟩
        have e2 : C w1 = C w2 := hL.2.symm.trans hR.2
        rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left hL, ite_eq_left hR, hcc ω w1 hL.2]
      · rw [ite_eq_right hR, mul_zero, zero_div]
        split_ifs with e1 e2
        · exact absurd ⟨e1.2.1.symm, hL.2.trans e2⟩ hR
        · rfl
        · rfl
    · rw [ite_eq_right hL, zero_mul, zero_div, ite_eq_right]
      exact fun e1 => hL ⟨e1.1.symm, e1.2.2.symm⟩
  have hpos : ∀ ω, 0 < p.mass ω → 0 < pmass q Y (A ω, B ω, C ω) := by
    intro ω hp
    rw [hQ ω]
    exact div_pos (mul_pos (atom_pos p _ hp) (atom_pos p _ hp)) (hcpos ω hp)
  have h := ent_le_cross p (fun ω => (A ω, B ω, C ω)) q Y hq hq1 hpos
  have hterm : ∀ ω, p.mass ω * bits (pmass q Y (A ω, B ω, C ω)) =
      p.mass ω * bits (atom p (fun ω => (A ω, C ω)) ω) +
        p.mass ω * bits (atom p (fun ω => (B ω, C ω)) ω) - p.mass ω * bits (atom p C ω) := by
    intro ω
    rcases (p.nonneg ω).lt_or_eq with hp | hp
    · rw [hQ ω, bits_div (mul_pos (atom_pos p _ hp) (atom_pos p _ hp)) (hcpos ω hp),
        bits_mul_pos (atom_pos p _ hp) (atom_pos p _ hp), hc]
      ring
    · rw [← hp]; simp
  rw [Finset.sum_congr rfl fun ω _ => hterm ω, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at h
  unfold ent at h ⊢
  linarith

/-- Product of two finite laws. -/
@[expose] def Law.prod (p : Law Ω) (r : Law Ω') : Law (Ω × Ω') where
  mass w := p.mass w.1 * r.mass w.2
  nonneg w := mul_nonneg (p.nonneg _) (r.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, r.total, mul_one, p.total]

theorem Law.prod_pos {p : Law Ω} {r : Law Ω'} {w : Ω × Ω'} (h : 0 < (p.prod r).mass w) :
    0 < p.mass w.1 ∧ 0 < r.mass w.2 := by
  change 0 < p.mass w.1 * r.mass w.2 at h
  refine ⟨lt_of_le_of_ne (p.nonneg _) fun e => ?_, lt_of_le_of_ne (r.nonneg _) fun e => ?_⟩
  · rw [← e, zero_mul] at h; exact lt_irrefl _ h
  · rw [← e, mul_zero] at h; exact lt_irrefl _ h

/-- Integration against a pushforward law. -/
theorem sum_map (p : Law Ω) (r : Law Ω') (f : Ω → Ω')
    (hf : ∀ ω', r.mass ω' = ∑ ω, if f ω = ω' then p.mass ω else 0) (g : Ω' → ℝ) :
    ∑ ω, p.mass ω * g (f ω) = ∑ ω', r.mass ω' * g ω' := by
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Entropy only depends on the pushforward law. -/
theorem ent_map (p : Law Ω) (r : Law Ω') (f : Ω → Ω')
    (hf : ∀ ω', r.mass ω' = ∑ ω, if f ω = ω' then p.mass ω else 0) (X : Ω' → α) :
    ent p (fun ω => X (f ω)) = ent r X := by
  have ha : ∀ ω, atom p (fun ω => X (f ω)) ω = atom r X (f ω) := by
    intro ω
    have h := sum_map p r f hf (fun ω' => if X (f ω) = X ω' then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    simpa [atom] using h
  unfold ent
  rw [Finset.sum_congr rfl fun ω _ => by rw [ha ω]]
  rw [sum_map p r f hf (fun ω' => bits (atom r X ω'))]

theorem atom_prod (p : Law Ω) (r : Law Ω') (X : Ω → α) (Y : Ω' → β) (w : Ω × Ω') :
    atom (p.prod r) (fun w => (X w.1, Y w.2)) w = atom p X w.1 * atom r Y w.2 := by
  unfold atom
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Prod.mk.injEq, Law.prod]
  split_ifs <;> simp_all

/-- Variables on distinct factors of a product law are independent. -/
theorem ent_prod (p : Law Ω) (r : Law Ω') (X : Ω → α) (Y : Ω' → β) :
    ent (p.prod r) (fun w => (X w.1, Y w.2)) = ent p X + ent r Y := by
  have hterm : ∀ a b, (p.prod r).mass (a, b) *
      bits (atom (p.prod r) (fun w => (X w.1, Y w.2)) (a, b)) =
      p.mass a * bits (atom p X a) * r.mass b + p.mass a * (r.mass b * bits (atom r Y b)) := by
    intro a b
    rw [atom_prod]
    simp only [Law.prod]
    rcases (p.nonneg a).lt_or_eq with ha | ha
    · rcases (r.nonneg b).lt_or_eq with hb | hb
      · rw [bits_mul_pos (atom_pos p X ha) (atom_pos r Y hb)]; ring
      · rw [← hb]; simp
    · rw [← ha]; simp
  unfold ent
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, r.total, p.total,
    mul_one, one_mul]
  ring

theorem ent_fst (p : Law Ω) (r : Law Ω') (X : Ω → α) :
    ent (p.prod r) (fun w => X w.1) = ent p X := by
  have h := ent_prod p r X (fun _ => ())
  rw [ent_const, add_zero] at h
  rw [← h]
  exact ent_congr _ _ _ fun ω ω' => by simp

theorem ent_snd (p : Law Ω) (r : Law Ω') (Y : Ω' → α) :
    ent (p.prod r) (fun w => Y w.2) = ent r Y := by
  have h := ent_prod p r (fun _ => ()) Y
  rw [ent_const, zero_add] at h
  rw [← h]
  exact ent_congr _ _ _ fun ω ω' => by simp

/-! ### Consequences of submodularity -/

/-- Subadditivity of entropy. -/
theorem ent_pair_le (p : Law Ω) (X : Ω → α) (Y : Ω → β) :
    ent p (fun ω => (X ω, Y ω)) ≤ ent p X + ent p Y := by
  have h := ent_submod p X Y (fun _ => ())
  rw [ent_const] at h
  have e1 : ent p (fun ω => (X ω, Y ω, ())) = ent p (fun ω => (X ω, Y ω)) :=
    ent_congr _ _ _ fun ω ω' => by simp
  have e2 : ent p (fun ω => (X ω, ())) = ent p X := ent_congr _ _ _ fun ω ω' => by simp
  have e3 : ent p (fun ω => (Y ω, ())) = ent p Y := ent_congr _ _ _ fun ω ω' => by simp
  linarith

/-- If `W` is a function of `X` and of `Y`, then `H(X,Y) + H(W) ≤ H(X) + H(Y)`. -/
theorem ent_common (p : Law Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    (hX : ∀ ω ω', X ω = X ω' → W ω = W ω') (hY : ∀ ω ω', Y ω = Y ω' → W ω = W ω') :
    ent p (fun ω => (X ω, Y ω)) + ent p W ≤ ent p X + ent p Y := by
  have h := ent_submod p X Y W
  have e1 : ent p (fun ω => (X ω, Y ω, W ω)) = ent p (fun ω => (X ω, Y ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1, e.2.1⟩, fun e => ⟨e.1, e.2, hX ω ω' e.1⟩⟩
  have e2 : ent p (fun ω => (X ω, W ω)) = ent p X := ent_congr _ _ _ fun ω ω' => by
    simp only [Prod.mk.injEq]; exact ⟨fun e => e.1, fun e => ⟨e, hX ω ω' e⟩⟩
  have e3 : ent p (fun ω => (Y ω, W ω)) = ent p Y := ent_congr _ _ _ fun ω ω' => by
    simp only [Prod.mk.injEq]; exact ⟨fun e => e.1, fun e => ⟨e, hY ω ω' e⟩⟩
  linarith

/-- Recovery: if `(U,V,R)` determines `Y` and `W` is a function both of `(U,V)` and of `R`,
with `R` and `Y` independent, then `H(W) + H(Y) ≤ H(U) + H(V)`. -/
theorem ent_recover (p : Law Ω) (R : Ω → α) (Y : Ω → β) (U V : Ω → γ) (W : Ω → δ)
    (hind : ent p (fun ω => (R ω, Y ω)) = ent p R + ent p Y)
    (hY : ∀ ω ω', U ω = U ω' → V ω = V ω' → R ω = R ω' → Y ω = Y ω')
    (hWR : ∀ ω ω', R ω = R ω' → W ω = W ω')
    (hWUV : ∀ ω ω', U ω = U ω' → V ω = V ω' → W ω = W ω') :
    ent p W + ent p Y ≤ ent p U + ent p V := by
  have h1 := ent_common p (fun ω => (U ω, V ω)) R W
    (fun ω ω' e => hWUV ω ω' (Prod.mk.inj e).1 (Prod.mk.inj e).2) hWR
  have h2 : ent p (fun ω => (R ω, Y ω)) ≤ ent p (fun ω => ((U ω, V ω), R ω)) :=
    ent_le_of_det _ _ _ fun ω ω' e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.2, hY ω ω' e.1.1 e.1.2 e.2⟩
  have h3 := ent_pair_le p U V
  linarith

section Group

variable {M : Type} [AddCommGroup M]

/-- Adding independent noise does not decrease entropy. -/
theorem ent_le_ent_add (p : Law Ω) (X Y : Ω → M)
    (hind : ent p (fun ω => (X ω, Y ω)) = ent p X + ent p Y) :
    ent p X ≤ ent p (fun ω => X ω + Y ω) := by
  have h := ent_pair_le p (fun ω => X ω + Y ω) Y
  have e : ent p (fun ω => (X ω + Y ω, Y ω)) = ent p (fun ω => (X ω, Y ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h2] at h1
        exact ⟨add_right_cancel h1, h2⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
  linarith

/-- Independent addition: for mutually independent `A, B, C`,
`H(A+B+C) - H(A+B) ≤ H(A+C) - H(A)`. -/
theorem ent_add_add_le (p : Law Ω) (A B C : Ω → M)
    (hind : ent p (fun ω => (A ω, B ω, C ω)) = ent p A + ent p B + ent p C) :
    ent p (fun ω => A ω + B ω + C ω) + ent p A ≤
      ent p (fun ω => A ω + B ω) + ent p (fun ω => A ω + C ω) := by
  have h := ent_common p (fun ω => (A ω + B ω, C ω)) (fun ω => (A ω + C ω, B ω))
    (fun ω => A ω + B ω + C ω)
    (fun ω ω' e => by
      simp only [Prod.mk.injEq] at e
      simp only [e.1, e.2])
    (fun ω ω' e => by
      simp only [Prod.mk.injEq] at e
      rw [add_right_comm, e.1, e.2, add_right_comm])
  have e : ent p (fun ω => ((A ω + B ω, C ω), (A ω + C ω, B ω))) =
      ent p (fun ω => (A ω, B ω, C ω)) := ent_congr _ _ _ fun ω ω' => by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      rw [h4] at h1
      exact ⟨add_right_cancel h1, h4, h2⟩
    · rintro ⟨h1, h2, h3⟩
      rw [h1, h2, h3]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have h1 := ent_pair_le p (fun ω => A ω + B ω) C
  have h2 := ent_pair_le p (fun ω => A ω + C ω) B
  linarith

end Group

/-! ### Pushforward laws and relabelling -/

/-- Pushforward of a finite law along a map to a finite type. -/
@[expose] def Law.map [Fintype α] (p : Law Ω) (f : Ω → α) : Law α where
  mass a := pmass p.mass f a
  nonneg a := Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [p.nonneg]
  total := by
    unfold pmass
    rw [Finset.sum_comm]
    simp [p.total]

theorem ent_eq_map [Fintype α] (p : Law Ω) (f : Ω → α) : ent p f = ent (p.map f) id :=
  ent_map p (p.map f) f (fun _ => rfl) id

theorem ent_id [Fintype α] (r : Law α) : ent r id = -∑ a, r.mass a * bits (r.mass a) := by
  unfold ent
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp [atom]

/-- Entropy is invariant under a law-preserving bijection of sample spaces. -/
theorem ent_equiv (p : Law Ω) (r : Law Ω') (e : Ω ≃ Ω') (he : ∀ ω, r.mass (e ω) = p.mass ω)
    (X : Ω' → α) : ent p (fun ω => X (e ω)) = ent r X := by
  refine ent_map p r e (fun ω' => ?_) X
  rw [Finset.sum_eq_single (e.symm ω')]
  · rw [ite_eq_left (e.apply_symm_apply ω'), ← he, e.apply_symm_apply]
  · intro b _ hb
    refine ite_eq_right fun h => hb ?_
    rw [← h, e.symm_apply_apply]
  · simp

section Triple

variable {Ω₁ Ω₂ Ω₃ : Type} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
variable (p₁ : Law Ω₁) (p₂ : Law Ω₂) (p₃ : Law Ω₃)

/-- Exchange of the last two factors of a triple product. -/
def swapLast : (Ω₁ × Ω₂) × Ω₃ ≃ (Ω₁ × Ω₃) × Ω₂ where
  toFun ω := ((ω.1.1, ω.2), ω.1.2)
  invFun ω := ((ω.1.1, ω.2), ω.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cyclic rotation of a triple product. -/
def rotateFirst : (Ω₁ × Ω₂) × Ω₃ ≃ (Ω₂ × Ω₃) × Ω₁ where
  toFun ω := ((ω.1.2, ω.2), ω.1.1)
  invFun ω := ((ω.2, ω.1.1), ω.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem ent_t12 (X : Ω₁ × Ω₂ → α) :
    ent ((p₁.prod p₂).prod p₃) (fun ω => X ω.1) = ent (p₁.prod p₂) X :=
  ent_fst _ _ X

theorem ent_t13 (X : Ω₁ × Ω₃ → α) :
    ent ((p₁.prod p₂).prod p₃) (fun ω => X (ω.1.1, ω.2)) = ent (p₁.prod p₃) X := by
  rw [← ent_fst (p₁.prod p₃) p₂ X]
  exact ent_equiv _ _ swapLast
    (fun ω => show p₁.mass ω.1.1 * p₃.mass ω.2 * p₂.mass ω.1.2 = _ by
      simp only [Law.prod]; ring)
    (fun w => X w.1)

theorem ent_t23 (X : Ω₂ × Ω₃ → α) :
    ent ((p₁.prod p₂).prod p₃) (fun ω => X (ω.1.2, ω.2)) = ent (p₂.prod p₃) X := by
  rw [← ent_fst (p₂.prod p₃) p₁ X]
  exact ent_equiv _ _ rotateFirst
    (fun ω => show p₂.mass ω.1.2 * p₃.mass ω.2 * p₁.mass ω.1.1 = _ by
      simp only [Law.prod]; ring)
    (fun w => X w.1)

/-- Mutual independence of the three factors of a triple product. -/
theorem ent_t123 (X₁ : Ω₁ → α) (X₂ : Ω₂ → β) (X₃ : Ω₃ → γ) :
    ent ((p₁.prod p₂).prod p₃) (fun ω => (X₁ ω.1.1, X₂ ω.1.2, X₃ ω.2)) =
      ent p₁ X₁ + ent p₂ X₂ + ent p₃ X₃ := by
  rw [← ent_prod p₁ p₂, ← ent_prod (p₁.prod p₂) p₃]
  exact ent_congr _ _ _ fun ω ω' => by simp only [Prod.mk.injEq, and_assoc]

/-- On a triple product the first pair is independent of the last factor. -/
theorem ent_t12_3 :
    ent ((p₁.prod p₂).prod p₃) (fun ω => (ω.1, ω.2)) =
      ent ((p₁.prod p₂).prod p₃) (fun ω => ω.1) + ent ((p₁.prod p₂).prod p₃) (fun ω => ω.2) := by
  rw [ent_fst _ _ (fun x => x), ent_snd _ _ (fun x => x)]
  exact ent_prod (p₁.prod p₂) p₃ (fun x => x) (fun x => x)

end Triple

end Entropy

/-! ## Independent addition and the dilate inequality -/

section Noise

variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Ω : Type} [Fintype Ω]

/-- The entropy of a single draw is the reviewed `quotientEntropy` at the zero subgroup. -/
theorem ent_id_eq_quotientEntropy (ν : Law G) : ent ν id = quotientEntropy ν ⊥ := by
  rw [ent_id]
  unfold quotientEntropy
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  unfold cosetMass
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    exact hb
  · simp

/-- The entropy of a difference of two independent draws is the reviewed
`differenceEntropy`. -/
theorem ent_sub_eq_differenceEntropy (ν : Law G) :
    ent (ν.prod ν) (fun w => w.1 - w.2) = differenceEntropy ν := by
  rw [ent_eq_map, ent_id]
  unfold differenceEntropy
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm : ((ν.prod ν).map (fun w => w.1 - w.2)).mass z = ∑ x, ν.mass x * ν.mass (x - z) := by
    change pmass (ν.prod ν).mass (fun w => w.1 - w.2) z = _
    unfold pmass
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (x - z)]
    · rw [ite_eq_left (sub_sub_cancel x z)]; rfl
    · intro b _ hb
      refine ite_eq_right fun h => hb ?_
      rw [← h, sub_sub_cancel]
    · simp
  rw [hm]

omit [Fintype G] in
theorem ent_neg (p : Law Ω) (X : Ω → G) : ent p (fun ω => -X ω) = ent p X :=
  ent_congr _ _ _ fun _ _ => neg_inj

omit [Fintype G] in
/-- Independent addition for actual finite laws: for independent `A, B, C` on product laws,
`H(A+B+C) - H(A+B) ≤ H(A+C) - H(A)`. -/
theorem independent_addition {Ω₁ Ω₂ Ω₃ : Type} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    (p₁ : Law Ω₁) (p₂ : Law Ω₂) (p₃ : Law Ω₃) (A : Ω₁ → G) (B : Ω₂ → G) (C : Ω₃ → G) :
    ent ((p₁.prod p₂).prod p₃) (fun ω => A ω.1.1 + B ω.1.2 + C ω.2) + ent p₁ A ≤
      ent (p₁.prod p₂) (fun w => A w.1 + B w.2) + ent (p₁.prod p₃) (fun w => A w.1 + C w.2) := by
  set T := (p₁.prod p₂).prod p₃
  have hA : ent T (fun ω => A ω.1.1) = ent p₁ A :=
    (ent_t12 p₁ p₂ p₃ (fun w => A w.1)).trans (ent_fst p₁ p₂ A)
  have hB : ent T (fun ω => B ω.1.2) = ent p₂ B :=
    (ent_t12 p₁ p₂ p₃ (fun w => B w.2)).trans (ent_snd p₁ p₂ B)
  have hC : ent T (fun ω => C ω.2) = ent p₃ C := ent_snd _ _ C
  have h := ent_add_add_le T (fun ω => A ω.1.1) (fun ω => B ω.1.2) (fun ω => C ω.2)
    (by rw [ent_t123, hA, hB, hC])
  have e1 : ent T (fun ω => A ω.1.1 + B ω.1.2) = ent (p₁.prod p₂) (fun w => A w.1 + B w.2) :=
    ent_t12 p₁ p₂ p₃ (fun w => A w.1 + B w.2)
  have e2 : ent T (fun ω => A ω.1.1 + C ω.2) = ent (p₁.prod p₃) (fun w => A w.1 + C w.2) :=
    ent_t13 p₁ p₂ p₃ (fun w => A w.1 + C w.2)
  linarith

/-- First step of the dilate inequality: `H(A - 2B) + H(C) ≤ H(A - B - C) + H(C - B)`. -/
theorem dilate_recover (ν : Law G) :
    ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - 2 • ω.1.2) + ent ((ν.prod ν).prod ν) (fun ω => ω.2)
      ≤ ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2 - ω.2) +
        ent ((ν.prod ν).prod ν) (fun ω => ω.2 - ω.1.2) := by
  refine ent_recover ((ν.prod ν).prod ν) (fun ω => ω.1) (fun ω => ω.2)
    (fun ω => ω.1.1 - ω.1.2 - ω.2) (fun ω => ω.2 - ω.1.2) (fun ω => ω.1.1 - 2 • ω.1.2)
    (ent_t12_3 ν ν ν) ?_ ?_ ?_
  · intro ω ω' hU _ hR
    have hU' : ω.1.1 - ω.1.2 - ω.2 = ω'.1.1 - ω'.1.2 - ω'.2 := hU
    have hR' : ω.1 = ω'.1 := hR
    rw [hR'] at hU'
    exact sub_right_injective hU'
  · intro ω ω' hR
    have hR' : ω.1 = ω'.1 := hR
    change ω.1.1 - 2 • ω.1.2 = ω'.1.1 - 2 • ω'.1.2
    rw [hR']
  · intro ω ω' hU hV
    have e : ∀ ω : (G × G) × G, ω.1.1 - 2 • ω.1.2 = (ω.1.1 - ω.1.2 - ω.2) + (ω.2 - ω.1.2) :=
      fun ω => by rw [two_smul]; abel
    have hU' : ω.1.1 - ω.1.2 - ω.2 = ω'.1.1 - ω'.1.2 - ω'.2 := hU
    have hV' : ω.2 - ω.1.2 = ω'.2 - ω'.1.2 := hV
    change ω.1.1 - 2 • ω.1.2 = ω'.1.1 - 2 • ω'.1.2
    rw [e ω, e ω', hU', hV']

/-- Second step of the dilate inequality: `H(A - B - C) + H(A) ≤ H(A - B) + H(A - C)`. -/
theorem dilate_add (ν : Law G) :
    ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2 - ω.2) + ent ν id ≤
      ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2) +
        ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.2) := by
  have a1 : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1) = ent ν id :=
    (ent_fst (ν.prod ν) ν (fun w => w.1)).trans (ent_fst ν ν id)
  have a2n : ent ((ν.prod ν).prod ν) (fun ω => -ω.1.2) = ent ν (fun x => -x) :=
    (ent_fst (ν.prod ν) ν (fun w => -w.2)).trans (ent_snd ν ν (fun x => -x))
  have a3n : ent ((ν.prod ν).prod ν) (fun ω => -ω.2) = ent ν (fun x => -x) :=
    ent_snd _ _ (fun x => -x)
  have hind : ent ((ν.prod ν).prod ν) (fun ω => (ω.1.1, -ω.1.2, -ω.2)) =
      ent ((ν.prod ν).prod ν) (fun ω => ω.1.1) + ent ((ν.prod ν).prod ν) (fun ω => -ω.1.2) +
        ent ((ν.prod ν).prod ν) (fun ω => -ω.2) := by
    rw [a1, a2n, a3n]
    exact ent_t123 ν ν ν id (fun x => -x) (fun x => -x)
  have h2 := ent_add_add_le ((ν.prod ν).prod ν) (fun ω => ω.1.1) (fun ω => -ω.1.2)
    (fun ω => -ω.2) hind
  simp only [← sub_eq_add_neg] at h2
  rw [a1] at h2
  exact h2

/-- The dilate inequality: for independent copies `A, B` of `Y`,
`H(A - 2B) ≤ H(Y) + 3 Δ(Y)` with `Δ(Y) = H(Y - Y') - H(Y)`. -/
theorem dilate (ν : Law G) :
    ent (ν.prod ν) (fun w => w.1 - 2 • w.2) ≤
      quotientEntropy ν ⊥ + 3 * (differenceEntropy ν - quotientEntropy ν ⊥) := by
  have hH := ent_id_eq_quotientEntropy ν
  have hD := ent_sub_eq_differenceEntropy ν
  have h1 := dilate_recover ν
  have h2 := dilate_add ν
  have a3 : ent ((ν.prod ν).prod ν) (fun ω => ω.2) = ent ν id :=
    ent_snd (ν.prod ν) ν (fun x : G => x)
  have eW : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - 2 • ω.1.2) =
      ent (ν.prod ν) (fun w => w.1 - 2 • w.2) :=
    ent_fst (ν.prod ν) ν (fun w : G × G => w.1 - 2 • w.2)
  have fV : (fun w : G × G => w.2 - w.1) = fun w => -(w.1 - w.2) :=
    funext fun w => (neg_sub _ _).symm
  have eV : ent ((ν.prod ν).prod ν) (fun ω => ω.2 - ω.1.2) = differenceEntropy ν := by
    refine (ent_t23 ν ν ν (fun w : G × G => w.2 - w.1)).trans ?_
    rw [fV, ent_neg (ν.prod ν) (fun w : G × G => w.1 - w.2)]
    exact hD
  have eAB : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2) = differenceEntropy ν :=
    (ent_fst (ν.prod ν) ν (fun w : G × G => w.1 - w.2)).trans hD
  have eAC : ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.2) = differenceEntropy ν :=
    (ent_t13 ν ν ν (fun w : G × G => w.1 - w.2)).trans hD
  rw [eW, a3, eV] at h1
  rw [eAB, eAC] at h2
  rw [← hH]
  generalize ent ((ν.prod ν).prod ν) (fun ω => ω.1.1 - ω.1.2 - ω.2) = u at h1 h2
  generalize ent (ν.prod ν) (fun w => w.1 - 2 • w.2) = x at h1 ⊢
  generalize ent ν id = y at h1 h2 ⊢
  generalize differenceEntropy ν = D at h1 h2 ⊢
  linarith

/-! ## Digit decomposition with conditional noise -/

variable {ι : Type} [Fintype ι]

/-- The linear form `T_z(x) = ∑ᵢ zᵢ xᵢ` with natural coefficients. -/
@[expose] def form (z : ι → ℕ) (x : ι → G) : G := ∑ i, z i • x i

omit [Fintype G] in
/-- Higher digits and last bit: `T_z = 2 T_b + T_r` for `z = 2b + r`. -/
theorem form_digits (z : ι → ℕ) (x : ι → G) :
    form z x = 2 • form (fun i => z i / 2) x + form (fun i => z i % 2) x := by
  unfold form
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Nat.div_add_mod (z i) 2]
  rw [add_smul, mul_smul]

/-- Entropy of `T_z(Z) + Y` for independent `Z ~ μ` and `Y ~ ν`. -/
@[expose] def noisyEnt (μ : Law (ι → G)) (ν : Law G) (z : ι → ℕ) : ℝ :=
  ent (μ.prod ν) (fun w => form z w.1 + w.2)

/-- Doubling step: with `Z ~ μ` and independent copies `Y, Y'` of `ν`,
`H(T_z + Y') + H(Y) ≤ H(T_b + Y) + H(T_r + Y' - 2Y)`. -/
theorem digit_recover (μ : Law (ι → G)) (ν : Law G) (z : ι → ℕ) :
    ent ((μ.prod ν).prod ν) (fun ω => form z ω.1.1 + ω.1.2) +
        ent ((μ.prod ν).prod ν) (fun ω => ω.2) ≤
      ent ((μ.prod ν).prod ν) (fun ω => form (fun i => z i / 2) ω.1.1 + ω.2) +
        ent ((μ.prod ν).prod ν) (fun ω => form (fun i => z i % 2) ω.1.1 + ω.1.2 - 2 • ω.2) := by
  refine ent_recover ((μ.prod ν).prod ν) (fun ω => ω.1) (fun ω => ω.2)
    (fun ω => form (fun i => z i / 2) ω.1.1 + ω.2)
    (fun ω => form (fun i => z i % 2) ω.1.1 + ω.1.2 - 2 • ω.2)
    (fun ω => form z ω.1.1 + ω.1.2) (ent_t12_3 μ ν ν) ?_ ?_ ?_
  · intro ω ω' hU _ hR
    have hU' : form (fun i => z i / 2) ω.1.1 + ω.2 = form (fun i => z i / 2) ω'.1.1 + ω'.2 := hU
    have hR' : ω.1 = ω'.1 := hR
    rw [hR'] at hU'
    exact add_left_cancel hU'
  · intro ω ω' hR
    have hR' : ω.1 = ω'.1 := hR
    change form z ω.1.1 + ω.1.2 = form z ω'.1.1 + ω'.1.2
    rw [hR']
  · intro ω ω' hU hV
    have e : ∀ ω : ((ι → G) × G) × G, form z ω.1.1 + ω.1.2 =
        2 • (form (fun i => z i / 2) ω.1.1 + ω.2) +
          (form (fun i => z i % 2) ω.1.1 + ω.1.2 - 2 • ω.2) :=
      fun ω => by rw [form_digits z ω.1.1, smul_add]; abel
    have hU' : form (fun i => z i / 2) ω.1.1 + ω.2 = form (fun i => z i / 2) ω'.1.1 + ω'.2 := hU
    have hV' : form (fun i => z i % 2) ω.1.1 + ω.1.2 - 2 • ω.2 =
        form (fun i => z i % 2) ω'.1.1 + ω'.1.2 - 2 • ω'.2 := hV
    change form z ω.1.1 + ω.1.2 = form z ω'.1.1 + ω'.1.2
    rw [e ω, e ω', hU', hV']

/-- Noise step: independent addition with `A = Y'`, `B = T_r`, `C = -2Y`. -/
theorem digit_noise (μ : Law (ι → G)) (ν : Law G) (r : ι → ℕ) :
    ent ((μ.prod ν).prod ν) (fun ω => form r ω.1.1 + ω.1.2 - 2 • ω.2) + ent ν id ≤
      noisyEnt μ ν r + ent (ν.prod ν) (fun w => w.1 - 2 • w.2) := by
  have mY : ent ((μ.prod ν).prod ν) (fun ω => ω.1.2) = ent ν id :=
    (ent_fst (μ.prod ν) ν (fun w : (ι → G) × G => w.2)).trans (ent_snd μ ν (fun y : G => y))
  have mT : ent ((μ.prod ν).prod ν) (fun ω => form r ω.1.1) = ent μ (form r) :=
    (ent_fst (μ.prod ν) ν (fun w : (ι → G) × G => form r w.1)).trans (ent_fst μ ν (form r))
  have mC : ent ((μ.prod ν).prod ν) (fun ω => -(2 • ω.2)) = ent ν (fun y => -(2 • y)) :=
    ent_snd (μ.prod ν) ν (fun y : G => -(2 • y))
  have hind : ent ((μ.prod ν).prod ν) (fun ω => (ω.1.2, form r ω.1.1, -(2 • ω.2))) =
      ent ((μ.prod ν).prod ν) (fun ω => ω.1.2) + ent ((μ.prod ν).prod ν) (fun ω => form r ω.1.1) +
        ent ((μ.prod ν).prod ν) (fun ω => -(2 • ω.2)) := by
    rw [mY, mT, mC]
    have h : ent ((μ.prod ν).prod ν) (fun ω => (form r ω.1.1, ω.1.2, -(2 • ω.2))) =
        ent μ (form r) + ent ν id + ent ν (fun y => -(2 • y)) :=
      ent_t123 μ ν ν (form r) (fun y : G => y) (fun y : G => -(2 • y))
    have hc : ent ((μ.prod ν).prod ν) (fun ω => (ω.1.2, form r ω.1.1, -(2 • ω.2))) =
        ent ((μ.prod ν).prod ν) (fun ω => (form r ω.1.1, ω.1.2, -(2 • ω.2))) :=
      ent_congr _ _ _ fun ω ω' => by
        simp only [Prod.mk.injEq]
        exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    rw [hc, h]
    ring
  have h := ent_add_add_le ((μ.prod ν).prod ν) (fun ω => ω.1.2) (fun ω => form r ω.1.1)
    (fun ω => -(2 • ω.2)) hind
  have f1 : (fun ω : ((ι → G) × G) × G => ω.1.2 + form r ω.1.1 + -(2 • ω.2)) =
      fun ω => form r ω.1.1 + ω.1.2 - 2 • ω.2 := funext fun ω => by abel
  have f2 : (fun ω : ((ι → G) × G) × G => ω.1.2 + form r ω.1.1) =
      fun ω => form r ω.1.1 + ω.1.2 := funext fun ω => add_comm _ _
  have f3 : (fun ω : ((ι → G) × G) × G => ω.1.2 + -(2 • ω.2)) =
      fun ω => ω.1.2 - 2 • ω.2 := funext fun ω => (sub_eq_add_neg _ _).symm
  have e2 : ent ((μ.prod ν).prod ν) (fun ω => form r ω.1.1 + ω.1.2) = noisyEnt μ ν r :=
    ent_fst (μ.prod ν) ν (fun w : (ι → G) × G => form r w.1 + w.2)
  have e3 : ent ((μ.prod ν).prod ν) (fun ω => ω.1.2 - 2 • ω.2) =
      ent (ν.prod ν) (fun w => w.1 - 2 • w.2) :=
    ent_t23 μ ν ν (fun w : G × G => w.1 - 2 • w.2)
  rw [f1, f2, f3, e2, e3, mY] at h
  exact h

/-- The digit inequality at one value of the conditioning variable:
`H(T_z + Y) + H(Y) ≤ H(T_b + Y) + H(T_r + Y) + 3 Δ(Y)`. -/
theorem digit_step (μ : Law (ι → G)) (ν : Law G) (z : ι → ℕ) :
    noisyEnt μ ν z + quotientEntropy ν ⊥ ≤
      noisyEnt μ ν (fun i => z i / 2) + noisyEnt μ ν (fun i => z i % 2) +
        3 * (differenceEntropy ν - quotientEntropy ν ⊥) := by
  have h1 := digit_recover μ ν z
  have h2 := digit_noise μ ν (fun i => z i % 2)
  have h3 := dilate ν
  have hH := ent_id_eq_quotientEntropy ν
  have eW : ent ((μ.prod ν).prod ν) (fun ω => form z ω.1.1 + ω.1.2) = noisyEnt μ ν z :=
    ent_fst (μ.prod ν) ν (fun w : (ι → G) × G => form z w.1 + w.2)
  have eY : ent ((μ.prod ν).prod ν) (fun ω => ω.2) = ent ν id :=
    ent_snd (μ.prod ν) ν (fun y : G => y)
  have eU : ent ((μ.prod ν).prod ν) (fun ω => form (fun i => z i / 2) ω.1.1 + ω.2) =
      noisyEnt μ ν (fun i => z i / 2) :=
    ent_t13 μ ν ν (fun w : (ι → G) × G => form (fun i => z i / 2) w.1 + w.2)
  rw [eW, eY, eU] at h1
  rw [← hH] at h3 ⊢
  generalize ent ((μ.prod ν).prod ν)
    (fun ω => form (fun i => z i % 2) ω.1.1 + ω.1.2 - 2 • ω.2) = v at h1 h2
  generalize ent (ν.prod ν) (fun w => w.1 - 2 • w.2) = x at h2 h3
  linarith

/-- Conditional entropy `H(T_z + Y | S)` for a family of conditional laws with weights. -/
@[expose] def condNoisyEnt {σ : Type} [Fintype σ] (w : σ → ℝ) (μ : σ → Law (ι → G))
    (ν : σ → Law G) (z : ι → ℕ) : ℝ :=
  ∑ s, w s * noisyEnt (μ s) (ν s) z

/-- Adding the independent noise `Y` does not decrease the entropy of `T_z`. -/
theorem ent_form_le_noisyEnt (μ : Law (ι → G)) (ν : Law G) (z : ι → ℕ) :
    ent μ (form z) ≤ noisyEnt μ ν z := by
  have h := ent_le_ent_add (μ.prod ν) (fun w => form z w.1) (fun w => w.2) (by
    rw [ent_fst μ ν (form z), ent_snd μ ν (fun y : G => y)]
    exact ent_prod μ ν (form z) (fun y : G => y))
  rw [ent_fst μ ν (form z)] at h
  exact h

/-- The printed `digits` claim. Let `S` take values `s` with weights `w s`, let `Z` have
conditional law `μ s` and the noise `Y₁` conditional law `ν s`, independent given `S`.
If every subset sum `T_r + Y₁` has conditional entropy at most `d`, if
`H(Y₁ | S) ≥ d - 3e` and `Δ(Y₁ | S) ≤ 18 e`, then every form with coefficients below `2^L`
satisfies `H(T_z | S) ≤ H(T_z + Y' | S) ≤ d + 57 L e`. -/
theorem digits {σ : Type} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (μ : σ → Law (ι → G)) (ν : σ → Law G) (d e : ℝ)
    (hsub : ∀ r : ι → ℕ, (∀ i, r i ≤ 1) → condNoisyEnt w μ ν r ≤ d)
    (hY : d - 3 * e ≤ ∑ s, w s * quotientEntropy (ν s) ⊥)
    (hΔ : ∑ s, w s * (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) ≤ 18 * e)
    (L : ℕ) (z : ι → ℕ) (hz : ∀ i, z i < 2 ^ L) :
    ∑ s, w s * ent (μ s) (form z) ≤ condNoisyEnt w μ ν z ∧
      condNoisyEnt w μ ν z ≤ d + 57 * L * e := by
  have hstep : ∀ z : ι → ℕ,
      condNoisyEnt w μ ν z ≤ condNoisyEnt w μ ν (fun i => z i / 2) + 57 * e := by
    intro z
    have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (digit_step (μ s) (ν s) z) (hw s))
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    have h3 : ∑ s, w s * (3 * (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥)) =
        3 * ∑ s, w s * (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hr := hsub (fun i => z i % 2) (fun i => Nat.le_of_lt_succ (Nat.mod_lt _ two_pos))
    unfold condNoisyEnt at hr ⊢
    linarith
  have hiter : ∀ n : ℕ, ∀ z : ι → ℕ,
      condNoisyEnt w μ ν z ≤ condNoisyEnt w μ ν (fun i => z i / 2 ^ n) + 57 * n * e := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have h1 := ih z
      have h2 := hstep (fun i => z i / 2 ^ n)
      have h3 : (fun i => z i / 2 ^ n / 2) = fun i => z i / 2 ^ (n + 1) := by
        funext i; rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [h3] at h2
      push_cast
      linarith
  have h0 : (fun i => z i / 2 ^ L) = fun _ => 0 := funext fun i => Nat.div_eq_of_lt (hz i)
  have hL := hiter L z
  rw [h0] at hL
  have hd := hsub (fun _ => 0) (fun _ => zero_le_one)
  refine ⟨Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (ent_form_le_noisyEnt (μ s) (ν s) z) (hw s), by linarith⟩

/-- The `digits` claim with coefficients in `{0, …, q-1}` and `L = ⌈log₂ q⌉`. -/
theorem digits_fin {σ : Type} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (μ : σ → Law (ι → G)) (ν : σ → Law G) (d e : ℝ)
    (hsub : ∀ r : ι → ℕ, (∀ i, r i ≤ 1) → condNoisyEnt w μ ν r ≤ d)
    (hY : d - 3 * e ≤ ∑ s, w s * quotientEntropy (ν s) ⊥)
    (hΔ : ∑ s, w s * (differenceEntropy (ν s) - quotientEntropy (ν s) ⊥) ≤ 18 * e)
    (q : ℕ) (z : ι → Fin q) :
    ∑ s, w s * ent (μ s) (fun x => ∑ i, (z i).val • x i) ≤ d + 57 * Nat.clog 2 q * e := by
  have h := digits w hw μ ν d e hsub hY hΔ (Nat.clog 2 q) (fun i => (z i).val)
    (fun i => lt_of_lt_of_le (z i).isLt (Nat.le_pow_clog one_lt_two q))
  exact h.1.trans h.2

end Noise

/-! ## Collision entropy of repeated sums -/

section Repeated

variable {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}

/-- Collision entropy `d_j = H₂(P^{*j})` of `j` repetitions of the list. -/
@[expose] def repeatedCollision (p : Fin k → Law G) (j : ℕ) : ℝ :=
  -bits (∑ z, (repeatedMass p j z) ^ 2)

/-- One more repetition convolves with the law `P`. -/
theorem repeatedMass_succ (p : Fin k → Law G) (t : ℕ) (z : G) :
    repeatedMass p (t + 1) z = ∑ y, sumMass p y * repeatedMass p t (z - y) := by
  unfold repeatedMass
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t + 1) => G)
    (fun y : G × (Fin t → G) => if ∑ j, (Fin.cons y.1 y.2 : Fin (t + 1) → G) j = z then
      ∏ j, sumMass p ((Fin.cons y.1 y.2 : Fin (t + 1) → G) j) else 0) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  dsimp only
  rw [Fin.sum_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : ∑ j, xs j = z - y
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; abel)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h']; abel)), mul_zero]

omit [AddCommGroup G] in
/-- Jensen's inequality for squares under a probability vector. -/
theorem sq_sum_le_sum_sq (P f : G → ℝ) (hP : ∀ y, 0 ≤ P y) (h1 : ∑ y, P y = 1) :
    (∑ y, P y * f y) ^ 2 ≤ ∑ y, P y * f y ^ 2 := by
  generalize hm : ∑ y, P y * f y = m
  have h0 : 0 ≤ ∑ y, P y * (f y - m) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hP y) (sq_nonneg _)
  have expand : ∑ y, P y * (f y - m) ^ 2 =
      ∑ y, P y * f y ^ 2 - 2 * m * ∑ y, P y * f y + m ^ 2 * ∑ y, P y := by
    calc ∑ y, P y * (f y - m) ^ 2
        = ∑ y, (P y * f y ^ 2 - 2 * m * (P y * f y) + m ^ 2 * P y) :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [expand, h1, hm] at h0
  nlinarith

/-- Convolution with a probability law does not increase the sum of squares. -/
theorem sum_sq_repeatedMass_succ_le (p : Fin k → Law G) (t : ℕ) :
    ∑ z, (repeatedMass p (t + 1) z) ^ 2 ≤ ∑ z, (repeatedMass p t z) ^ 2 := by
  simp_rw [repeatedMass_succ]
  calc ∑ z, (∑ y, sumMass p y * repeatedMass p t (z - y)) ^ 2
      ≤ ∑ z, ∑ y, sumMass p y * (repeatedMass p t (z - y)) ^ 2 :=
        Finset.sum_le_sum fun z _ => sq_sum_le_sum_sq (sumMass p) _ (sumMass_nonneg p)
          (sumMass_total p)
    _ = ∑ y, sumMass p y * ∑ z, (repeatedMass p t z) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun z => rfl)
    _ = ∑ z, (repeatedMass p t z) ^ 2 := by rw [← Finset.sum_mul, sumMass_total, one_mul]

theorem sum_sq_repeatedMass_pos (p : Fin k → Law G) (t : ℕ) :
    0 < ∑ z, (repeatedMass p t z) ^ 2 := by
  simp_rw [repeatedMass_eq]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun z _ => sq_nonneg _) fun h => ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).1 h.symm
  have ht := sumMass_total (fun _ : Fin t => sumLaw p)
  rw [Finset.sum_eq_zero fun z hz => pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (h0 z hz)] at ht
  exact zero_ne_one ht

theorem sum_sq_repeatedMass_le_one (p : Fin k → Law G) (t : ℕ) :
    ∑ z, (repeatedMass p t z) ^ 2 ≤ 1 := by
  simp_rw [repeatedMass_eq]
  calc ∑ z, (sumMass (fun _ : Fin t => sumLaw p) z) ^ 2
      ≤ ∑ z, sumMass (fun _ : Fin t => sumLaw p) z := Finset.sum_le_sum fun z _ => by
        have h0 := sumMass_nonneg (fun _ : Fin t => sumLaw p) z
        have h1 : sumMass (fun _ : Fin t => sumLaw p) z ≤ 1 := by
          rw [← sumMass_total (fun _ : Fin t => sumLaw p)]
          exact Finset.single_le_sum (fun z _ => sumMass_nonneg _ z) (Finset.mem_univ z)
        nlinarith
    _ = 1 := sumMass_total _

theorem repeatedCollision_nonneg (p : Fin k → Law G) (t : ℕ) : 0 ≤ repeatedCollision p t := by
  unfold repeatedCollision
  rw [neg_nonneg]
  exact bits_nonpos (Finset.sum_nonneg fun z _ => sq_nonneg _) (sum_sq_repeatedMass_le_one p t)

/-- The collision entropies `d_j = H₂(P^{*j})` are nondecreasing in `j`. -/
theorem repeatedCollision_mono (p : Fin k → Law G) : Monotone (repeatedCollision p) := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold repeatedCollision
  rw [neg_le_neg_iff]
  exact bits_le_bits (sum_sq_repeatedMass_pos p (t + 1)) (sum_sq_repeatedMass_succ_le p t)

end Repeated

/-! ## The scale argument -/

/-- The quantitative induction over `2000 L` scales: if at every scale `a ≥ a₀`
`M ≤ 1.04 (d_{4a} + 57 L (d_{4a} - d_a))` for a nondecreasing `d` with `d_{a₀} ≥ 0`,
then `d_{4^{2000 L} a₀} ≥ 0.9 M`. -/
theorem scale_argument (dj : ℕ → ℝ) (hmono : Monotone dj) (M : ℝ) (L a₀ : ℕ) (hL : 1 ≤ L)
    (hnn : 0 ≤ dj a₀)
    (hkey : ∀ a, a₀ ≤ a → M ≤ 104 / 100 * (dj (4 * a) + 57 * L * (dj (4 * a) - dj a))) :
    9 / 10 * M ≤ dj (4 ^ (2000 * L) * a₀) := by
  set N := 2000 * L with hN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < N := by rw [hN]; push_cast; linarith
  have hfin : 0 ≤ dj (4 ^ N * a₀) :=
    hnn.trans (hmono (Nat.le_mul_of_pos_left a₀ (pow_pos (by norm_num) N)))
  by_contra hcon
  rw [not_le] at hcon
  have hM : 0 < M := by
    by_contra hM; rw [not_lt] at hM; linarith
  -- telescoping over the scales `4^i a₀`
  have htel : ∑ i ∈ Finset.range N, (dj (4 ^ (i + 1) * a₀) - dj (4 ^ i * a₀)) =
      dj (4 ^ N * a₀) - dj a₀ := by
    rw [Finset.sum_range_sub (fun i => dj (4 ^ i * a₀)) N]
    simp
  have hsmall : ∃ i ∈ Finset.range N,
      dj (4 ^ (i + 1) * a₀) - dj (4 ^ i * a₀) ≤ 9 / 10 * M / N := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 (by
      rw [hN]; exact Nat.mul_pos (by norm_num) hL)⟩ ?_
    rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hNpos.ne']
    linarith
  obtain ⟨i, hi, he⟩ := hsmall
  have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
  have hk := hkey (4 ^ i * a₀) (Nat.le_mul_of_pos_left a₀ (pow_pos (by norm_num) i))
  have h4 : 4 * (4 ^ i * a₀) = 4 ^ (i + 1) * a₀ := by ring
  rw [h4] at hk
  have hup : dj (4 ^ (i + 1) * a₀) ≤ dj (4 ^ N * a₀) :=
    hmono (Nat.mul_le_mul_right a₀ (Nat.pow_le_pow_right (by norm_num) hi'))
  have he' : (L : ℝ) * (dj (4 ^ (i + 1) * a₀) - dj (4 ^ i * a₀)) ≤ 9 / 10 * M / 2000 := by
    calc (L : ℝ) * (dj (4 ^ (i + 1) * a₀) - dj (4 ^ i * a₀)) ≤ L * (9 / 10 * M / N) :=
          mul_le_mul_of_nonneg_left he hLpos.le
      _ = 9 / 10 * M / 2000 := by rw [hN]; push_cast; field_simp
  nlinarith

/-! ## Lemma `lem:nine` from the per-scale estimate -/

section LemmaNine

variable {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}

/-- The cost `ℓ(B) + s ∑ᵢ H₂(q_B Xᵢ)` whose minimum over subgroups is `M_s`. -/
@[expose] def costM (p : Fin k → Law G) (s : ℝ) (B : AddSubgroup G) : ℝ :=
  logSize B + s * ∑ i, collision (p i) B

/-- The scale argument of Lemma `lem:nine` for the actual repeated sums: if at every scale
`a ≥ a₀` some subgroup has cost at most `1.04 (d + 57 L e)` with `d = H₂(P^{*4a})` and
`e = d - H₂(P^{*a})`, then a minimiser `B` of the cost (so `costM p s B = M_s`) satisfies
`0.9 M_s ≤ H₂(P^{*t})` for every `t ≥ 4^{2000 L} a₀`. -/
theorem lemNine_of_scale (p : Fin k → Law G) (s : ℝ) (L a₀ : ℕ) (hL : 1 ≤ L)
    (hkey : ∀ a, a₀ ≤ a → ∃ B : AddSubgroup G, costM p s B ≤
      104 / 100 * (repeatedCollision p (4 * a) +
        57 * L * (repeatedCollision p (4 * a) - repeatedCollision p a))) :
    ∃ B : AddSubgroup G, (∀ B', costM p s B ≤ costM p s B') ∧
      ∀ t, 4 ^ (2000 * L) * a₀ ≤ t → 9 / 10 * costM p s B ≤ repeatedCollision p t := by
  obtain ⟨B, hB⟩ := Finite.exists_min (costM p s)
  refine ⟨B, hB, fun t ht => ?_⟩
  have h := scale_argument (repeatedCollision p) (repeatedCollision_mono p) (costM p s B) L a₀
    hL (repeatedCollision_nonneg p a₀) (fun a ha => by
      obtain ⟨B', hB'⟩ := hkey a ha
      exact (hB B').trans hB')
  exact h.trans (repeatedCollision_mono p ht)

end LemmaNine

/-! ## Conditional laws and conditionally independent draws -/

section Conditional

variable {Ω σ α β : Type} [Fintype Ω]

theorem pmass_nonneg (p : Law Ω) (S : Ω → σ) (s : σ) : 0 ≤ pmass p.mass S s :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [p.nonneg]

theorem atom_eq_pmass (p : Law Ω) (S : Ω → σ) (ω : Ω) : atom p S ω = pmass p.mass S (S ω) :=
  Finset.sum_congr rfl fun ω' _ => by
    by_cases h : S ω = S ω'
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Laws with equal masses give equal entropies. -/
theorem ent_congr_law (p r : Law Ω) (h : ∀ ω, p.mass ω = r.mass ω) (X : Ω → α) :
    ent p X = ent r X :=
  ent_map p r id (fun ω' => by
    simp only [id, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact (h ω').symm) X

/-- Conditional law given `S = s`; the law `p` itself when `{S = s}` is null. -/
@[expose] def condLaw (p : Law Ω) (S : Ω → σ) (s : σ) : Law Ω :=
  if h : 0 < pmass p.mass S s then
    { mass := fun ω => if S ω = s then p.mass ω / pmass p.mass S s else 0
      nonneg := fun ω => by
        split_ifs
        · exact div_nonneg (p.nonneg ω) h.le
        · exact le_rfl
      total := by
        have e : ∀ ω, (if S ω = s then p.mass ω / pmass p.mass S s else 0) =
            (if S ω = s then p.mass ω else 0) / pmass p.mass S s := fun ω => by
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.sum_div]
        exact div_self h.ne' }
  else p

theorem condLaw_mass (p : Law Ω) (S : Ω → σ) {s : σ} (h : 0 < pmass p.mass S s) (ω : Ω) :
    (condLaw p S s).mass ω = if S ω = s then p.mass ω / pmass p.mass S s else 0 := by
  unfold condLaw; rw [dite_eq_left h]

/-- Chain rule: `H(X, S) = H(S) + ∑ₛ P(S = s) H(X | S = s)`. -/
theorem ent_chain [Fintype σ] (p : Law Ω) (X : Ω → α) (S : Ω → σ) :
    ent p (fun ω => (X ω, S ω)) =
      ent p S + ∑ s, pmass p.mass S s * ent (condLaw p S s) X := by
  have key : ∀ s, pmass p.mass S s * ent (condLaw p S s) X =
      -∑ ω, (if S ω = s then p.mass ω *
        (bits (atom p (fun ω => (X ω, S ω)) ω) - bits (atom p S ω)) else 0) := by
    intro s
    rcases (pmass_nonneg p S s).lt_or_eq with hs | hs
    · unfold ent
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [condLaw_mass p S hs]
      by_cases hω : S ω = s
      · rw [ite_eq_left hω, ite_eq_left hω]
        have hS : atom p S ω = pmass p.mass S s := by rw [atom_eq_pmass, hω]
        have hat : atom (condLaw p S s) X ω =
            atom p (fun ω => (X ω, S ω)) ω / pmass p.mass S s := by
          unfold atom
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [condLaw_mass p S hs]
          by_cases hx : X ω = X ω'
          · by_cases hs' : S ω' = s
            · rw [ite_eq_left hx, ite_eq_left hs', ite_eq_left (Prod.ext hx (hω.trans hs'.symm))]
            · rw [ite_eq_left hx, ite_eq_right hs', ite_eq_right, zero_div]
              exact fun h => hs' ((Prod.mk.inj h).2.symm.trans hω)
          · rw [ite_eq_right hx, ite_eq_right, zero_div]
            exact fun h => hx (Prod.mk.inj h).1
        rcases (p.nonneg ω).lt_or_eq with hp | hp
        · rw [hat, bits_div (atom_pos p _ hp) hs, hS]
          field_simp
        · rw [← hp]; simp
      · rw [ite_eq_right hω, ite_eq_right hω, zero_mul, mul_zero]
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => by
        split_ifs <;> simp [p.nonneg]).1 hs.symm
      rw [← hs, zero_mul, eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun ω hω' => ?_
      by_cases hω : S ω = s
      · have := h0 ω hω'
        rw [ite_eq_left hω] at this
        rw [ite_eq_left hω, this, zero_mul]
      · rw [ite_eq_right hω]
  rw [Finset.sum_congr rfl fun s _ => key s, Finset.sum_neg_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold ent
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Two draws that are conditionally independent given `S`. -/
theorem relProd_row (p : Law Ω) (S : Ω → σ) (ω₁ : Ω) :
    ∑ ω₂, (if S ω₁ = S ω₂ then p.mass ω₁ * p.mass ω₂ / atom p S ω₁ else 0) = p.mass ω₁ := by
  have e : ∀ ω₂, (if S ω₁ = S ω₂ then p.mass ω₁ * p.mass ω₂ / atom p S ω₁ else 0) =
      p.mass ω₁ / atom p S ω₁ * (if S ω₁ = S ω₂ then p.mass ω₂ else 0) := fun ω₂ => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun ω₂ _ => e ω₂, ← Finset.mul_sum]
  change p.mass ω₁ / atom p S ω₁ * atom p S ω₁ = p.mass ω₁
  rcases (p.nonneg ω₁).lt_or_eq with hp | hp
  · exact div_mul_cancel₀ _ (atom_pos p S hp).ne'
  · rw [← hp]; simp

/-- The relative product: two draws of `p` that are independent given `S`. -/
@[expose] def relProd (p : Law Ω) (S : Ω → σ) : Law (Ω × Ω) where
  mass w := if S w.1 = S w.2 then p.mass w.1 * p.mass w.2 / atom p S w.1 else 0
  nonneg w := by
    split_ifs
    · exact div_nonneg (mul_nonneg (p.nonneg _) (p.nonneg _)) (atom_nonneg p S _)
    · exact le_rfl
  total := by
    rw [Fintype.sum_prod_type, ← p.total]
    exact Finset.sum_congr rfl fun ω₁ _ => relProd_row p S ω₁

theorem relProd_symm (p : Law Ω) (S : Ω → σ) (w : Ω × Ω) :
    (relProd p S).mass (Equiv.prodComm Ω Ω w) = (relProd p S).mass w := by
  change (if S w.2 = S w.1 then p.mass w.2 * p.mass w.1 / atom p S w.2 else 0) =
    (if S w.1 = S w.2 then p.mass w.1 * p.mass w.2 / atom p S w.1 else 0)
  by_cases h : S w.1 = S w.2
  · rw [ite_eq_left h.symm, ite_eq_left h, atom_eq_of_eq p S h.symm, mul_comm (p.mass w.2)]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem relProd_marg_fst (p : Law Ω) (S : Ω → σ) (ω₁ : Ω) :
    p.mass ω₁ = ∑ w, if w.1 = ω₁ then (relProd p S).mass w else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ω₁]
  · rw [← relProd_row p S ω₁]
    exact Finset.sum_congr rfl fun ω₂ _ => by rw [ite_eq_left rfl]; rfl
  · intro b _ hb
    exact Finset.sum_eq_zero fun ω₂ _ => ite_eq_right hb
  · simp

theorem relProd_marg_snd (p : Law Ω) (S : Ω → σ) (ω₂ : Ω) :
    p.mass ω₂ = ∑ w, if w.2 = ω₂ then (relProd p S).mass w else 0 := by
  rw [relProd_marg_fst p S ω₂, ← Equiv.sum_comp (Equiv.prodComm Ω Ω)]
  exact Finset.sum_congr rfl fun w _ => by rw [relProd_symm]; rfl

theorem ent_relProd_fst (p : Law Ω) (S : Ω → σ) (X : Ω → α) :
    ent (relProd p S) (fun w => X w.1) = ent p X :=
  ent_map _ _ Prod.fst (relProd_marg_fst p S) X

theorem ent_relProd_snd (p : Law Ω) (S : Ω → σ) (X : Ω → α) :
    ent (relProd p S) (fun w => X w.2) = ent p X :=
  ent_map _ _ Prod.snd (relProd_marg_snd p S) X

theorem relProd_pos (p : Law Ω) (S : Ω → σ) {w : Ω × Ω} (h : 0 < (relProd p S).mass w) :
    S w.1 = S w.2 ∧ 0 < p.mass w.1 ∧ 0 < p.mass w.2 := by
  change 0 < (if S w.1 = S w.2 then p.mass w.1 * p.mass w.2 / atom p S w.1 else 0) at h
  by_cases hS : S w.1 = S w.2
  · rw [ite_eq_left hS] at h
    refine ⟨hS, lt_of_le_of_ne (p.nonneg _) fun e => ?_, lt_of_le_of_ne (p.nonneg _) fun e => ?_⟩
    · rw [← e, zero_mul, zero_div] at h; exact lt_irrefl _ h
    · rw [← e, mul_zero, zero_div] at h; exact lt_irrefl _ h
  · rw [ite_eq_right hS] at h; exact absurd h (lt_irrefl _)

/-- Functions of the two draws that each determine `S` are conditionally independent:
`H(F₁, F'₂) = H(F) + H(F') - H(S)` on the relative product. -/
theorem ent_relProd_pair (p : Law Ω) (S : Ω → σ) (F : Ω → α) (F' : Ω → β)
    (hF : ∀ ω ω', F ω = F ω' → S ω = S ω') (hF' : ∀ ω ω', F' ω = F' ω' → S ω = S ω') :
    ent (relProd p S) (fun w => (F w.1, F' w.2)) = ent p F + ent p F' - ent p S := by
  have hat : ∀ w : Ω × Ω, S w.1 = S w.2 → atom (relProd p S) (fun w => (F w.1, F' w.2)) w =
      atom p F w.1 * atom p F' w.2 / atom p S w.1 := by
    intro w hw
    unfold atom
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Prod.mk.injEq]
    by_cases ha : F w.1 = F a
    · by_cases hb : F' w.2 = F' b
      · have hab : S a = S b := (hF _ _ ha).symm.trans (hw.trans (hF' _ _ hb))
        rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb]
        change (if S a = S b then p.mass a * p.mass b / atom p S a else 0) = _
        rw [ite_eq_left hab, atom_eq_of_eq p S (hF _ _ ha).symm]
        rfl
      · rw [ite_eq_right fun h => hb h.2, ite_eq_right hb, mul_zero, zero_div]
    · rw [ite_eq_right fun h => ha h.1, ite_eq_right ha, zero_mul, zero_div]
  have hterm : ∀ w : Ω × Ω, (relProd p S).mass w *
      bits (atom (relProd p S) (fun w => (F w.1, F' w.2)) w) =
      (relProd p S).mass w * bits (atom p F w.1) + (relProd p S).mass w * bits (atom p F' w.2) -
        (relProd p S).mass w * bits (atom p S w.1) := by
    intro w
    rcases ((relProd p S).nonneg w).lt_or_eq with hw | hw
    · obtain ⟨hS, h1, h2⟩ := relProd_pos p S hw
      rw [hat w hS, bits_div (mul_pos (atom_pos p F h1) (atom_pos p F' h2)) (atom_pos p S h1),
        bits_mul_pos (atom_pos p F h1) (atom_pos p F' h2)]
      ring
    · rw [← hw]; simp
  unfold ent
  rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_map _ p Prod.fst (relProd_marg_fst p S) (fun ω => bits (atom p F ω)),
    sum_map _ p Prod.snd (relProd_marg_snd p S) (fun ω => bits (atom p F' ω)),
    sum_map _ p Prod.fst (relProd_marg_fst p S) (fun ω => bits (atom p S ω))]
  ring

end Conditional

/-! ## Conditional noise from two dependent blocks -/

section Blocks

variable {G : Type} [Fintype G] [AddCommGroup G] {Ω : Type} [Fintype Ω]

/-- The mean `E_s Δ(Law(U | S = s))` of difference growth over conditional laws. -/
@[expose] def condDelta (p : Law Ω) (U S : Ω → G) : ℝ :=
  ∑ s, pmass p.mass S s *
    (differenceEntropy ((condLaw p S s).map U) - quotientEntropy ((condLaw p S s).map U) ⊥)

theorem differenceEntropy_map (c : Law Ω) (U : Ω → G) :
    differenceEntropy (c.map U) = ent (c.prod c) (fun w => U w.1 - U w.2) := by
  rw [← ent_sub_eq_differenceEntropy]
  refine (ent_map (c.prod c) ((c.map U).prod (c.map U)) (fun w => (U w.1, U w.2))
    (fun v => ?_) (fun v : G × G => v.1 - v.2)).symm
  change pmass c.mass U v.1 * pmass c.mass U v.2 = _
  unfold pmass
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : U a = v.1
  · by_cases hb : U b = v.2
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (Prod.ext ha hb)]; rfl
    · rw [ite_eq_right hb, mul_zero, ite_eq_right fun h => hb (congrArg Prod.snd h)]
  · rw [ite_eq_right ha, zero_mul, ite_eq_right fun h => ha (congrArg Prod.fst h)]

/-- **Joint entropy of two copies shifted by common noise.** Let `A = U(ω₁)` and `A' = U(ω₂)`
be independent with the same law, from the product `P × P`, and let `B = V(ω₃)` be
independent of both, with `ω₃` drawn from an arbitrary law `Q`. Then
`H(A - A') + H(B) ≤ H(A + B, A' + B)`. Laws `P, Q` on the group itself are the case
`U = V = id`.

The proof applies `ent_common` to `X = (A + B, A' + B)`, `Y = (A, A')` and `W = A - A'`,
which is a function of `X` and of `Y`. The pair `(X, Y)` has the level sets of `((A, A'), B)`,
so `H(X, Y) = H(A, A') + H(B)` by `ent_congr` and `ent_prod`. -/
theorem ent_sub_add_le_ent_pair_add {Ω Ω' G : Type} [Fintype Ω] [Fintype Ω'] [AddCommGroup G]
    (P : Law Ω) (Q : Law Ω') (U : Ω → G) (V : Ω' → G) :
    ent (P.prod P) (fun w => U w.1 - U w.2) + ent Q V ≤
      ent ((P.prod P).prod Q) (fun ω => (U ω.1.1 + V ω.2, U ω.1.2 + V ω.2)) := by
  have h := ent_common ((P.prod P).prod Q) (fun ω => (U ω.1.1 + V ω.2, U ω.1.2 + V ω.2))
    (fun ω => (U ω.1.1, U ω.1.2)) (fun ω => U ω.1.1 - U ω.1.2)
    (fun ω ω' e => by
      simp only [Prod.mk.injEq] at e
      show U ω.1.1 - U ω.1.2 = U ω'.1.1 - U ω'.1.2
      rw [← add_sub_add_right_eq_sub (U ω.1.1) (U ω.1.2) (V ω.2), e.1, e.2,
        add_sub_add_right_eq_sub])
    (fun ω ω' e => by
      simp only [Prod.mk.injEq] at e
      show U ω.1.1 - U ω.1.2 = U ω'.1.1 - U ω'.1.2
      rw [e.1, e.2])
  have hXY : ent ((P.prod P).prod Q)
        (fun ω => ((U ω.1.1 + V ω.2, U ω.1.2 + V ω.2), (U ω.1.1, U ω.1.2))) =
      ent (P.prod P) (fun w => (U w.1, U w.2)) + ent Q V := by
    rw [← ent_prod (P.prod P) Q (fun w => (U w.1, U w.2)) V]
    refine ent_congr _ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      rw [h2] at h1
      exact ⟨⟨h2, h3⟩, add_left_cancel h1⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨⟨by rw [h2, h4], by rw [h3, h4]⟩, h2, h3⟩
  have hY : ent ((P.prod P).prod Q) (fun ω => (U ω.1.1, U ω.1.2)) =
      ent (P.prod P) (fun w => (U w.1, U w.2)) :=
    ent_fst (P.prod P) Q (fun w => (U w.1, U w.2))
  have hW : ent ((P.prod P).prod Q) (fun ω => U ω.1.1 - U ω.1.2) =
      ent (P.prod P) (fun w => U w.1 - U w.2) :=
    ent_fst (P.prod P) Q (fun w => U w.1 - U w.2)
  linarith

omit [Fintype G] in
/-- `Δ(A) ≤ 2 (H(A + A') - H(A))` for independent copies: `H(A - A') + H(A) ≤ 2 H(A + A')`. -/
theorem delta_le_sum (c : Law Ω) (U : Ω → G) :
    ent (c.prod c) (fun w => U w.1 - U w.2) + ent c U ≤
      2 * ent (c.prod c) (fun w => U w.1 + U w.2) := by
  have h := (ent_sub_add_le_ent_pair_add c c U U).trans
    (ent_pair_le ((c.prod c).prod c) (fun ω => U ω.1.1 + U ω.2) (fun ω => U ω.1.2 + U ω.2))
  have e3 : ent ((c.prod c).prod c) (fun ω => U ω.1.1 + U ω.2) =
      ent (c.prod c) (fun w => U w.1 + U w.2) := ent_t13 c c c (fun w : Ω × Ω => U w.1 + U w.2)
  have e4 : ent ((c.prod c).prod c) (fun ω => U ω.1.2 + U ω.2) =
      ent (c.prod c) (fun w => U w.1 + U w.2) := ent_t23 c c c (fun w : Ω × Ω => U w.1 + U w.2)
  rwa [e3, e4, ← two_mul] at h

omit [Fintype G] in
/-- Core of `(bsg)`: for `L = U₁ + V₂ = U₂ + V₁` on two draws independent given `S = U - V`,
`H(L) ≤ 2 H(U) + 2 H(V) - 2 H(U,V) + H(S)`. -/
theorem bsg_core (p : Law Ω) (U V : Ω → G) :
    ent (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 + V w.2) ≤
      2 * ent p U + 2 * ent p V - 2 * ent p (fun ω => (U ω, V ω)) +
        ent p (fun ω => U ω - V ω) := by
  have hsupp : ∀ w : Ω × Ω, 0 < (relProd p (fun ω => U ω - V ω)).mass w →
      U w.2 = U w.1 - V w.1 + V w.2 := fun w hw => by
    have hs : U w.1 - V w.1 = U w.2 - V w.2 := (relProd_pos p _ hw).1
    rw [hs]; abel
  have h := ent_submod (relProd p (fun ω => U ω - V ω)) (fun w => U w.1) (fun w => V w.1)
    (fun w => U w.1 + V w.2)
  have e1 : ent (relProd p (fun ω => U ω - V ω)) (fun w => (U w.1, V w.1, U w.1 + V w.2)) =
      ent (relProd p (fun ω => U ω - V ω)) (fun w => ((U w.1, V w.1), (U w.2, V w.2))) := by
    refine ent_congr_supp _ _ _ fun w w' hw hw' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [h1] at h3
      have hV := add_left_cancel h3
      exact ⟨⟨h1, h2⟩, by rw [hsupp w hw, hsupp w' hw', h1, h2, hV], hV⟩
    · rintro ⟨⟨h1, h2⟩, _, h4⟩
      exact ⟨h1, h2, by rw [h1, h4]⟩
  have e2 := ent_relProd_pair p (fun ω => U ω - V ω) (fun ω => (U ω, V ω)) (fun ω => (U ω, V ω))
    (fun ω ω' h => by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
    (fun ω ω' h => by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
  have e3 : ent (relProd p (fun ω => U ω - V ω)) (fun w => (U w.1, U w.1 + V w.2)) =
      ent (relProd p (fun ω => U ω - V ω)) (fun w => (U w.1, V w.2)) :=
    ent_congr _ _ _ fun w w' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_left_cancel h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
  have e4 : ent (relProd p (fun ω => U ω - V ω)) (fun w => (V w.1, U w.1 + V w.2)) =
      ent (relProd p (fun ω => U ω - V ω)) (fun w => (V w.1, U w.2)) := by
    refine ent_congr_supp _ _ _ fun w w' hw hw' => ?_
    have hL : ∀ w : Ω × Ω, 0 < (relProd p (fun ω => U ω - V ω)).mass w →
        U w.1 + V w.2 = U w.2 + V w.1 := fun w hw => by rw [hsupp w hw]; abel
    simp only [Prod.mk.injEq]
    rw [hL w hw, hL w' hw']
    constructor
    · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, add_right_cancel h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
  have p3 := ent_pair_le (relProd p (fun ω => U ω - V ω)) (fun w => U w.1) (fun w => V w.2)
  have p4 := ent_pair_le (relProd p (fun ω => U ω - V ω)) (fun w => V w.1) (fun w => U w.2)
  rw [ent_relProd_fst, ent_relProd_snd] at p3 p4
  linarith

/-- The conditional Balog–Szemerédi–Gowers estimate `(bsg)` for possibly dependent `U, V`:
`E_s Δ(Law(U | S = s)) ≤ 6 I(U;V) + 4 H(S) - 2 H(U) - 2 H(V)` with `S = U - V`. -/
theorem bsg (p : Law Ω) (U V : Ω → G) :
    condDelta p U (fun ω => U ω - V ω) ≤
      6 * (ent p U + ent p V - ent p (fun ω => (U ω, V ω))) +
        4 * ent p (fun ω => U ω - V ω) - 2 * ent p U - 2 * ent p V := by
  have hc : ∀ s, 0 < pmass p.mass (fun ω => U ω - V ω) s → ∀ ω,
      0 < (condLaw p (fun ω => U ω - V ω) s).mass ω → U ω - V ω = s := fun s hs ω hω => by
    rw [condLaw_mass p _ hs] at hω
    by_contra h; rw [ite_eq_right h] at hω; exact lt_irrefl _ hω
  -- the weights of the first coordinate under the relative product
  have hw : ∀ s, pmass (relProd p (fun ω => U ω - V ω)).mass (fun w => U w.1 - V w.1) s =
      pmass p.mass (fun ω => U ω - V ω) s := fun s => by
    have h := sum_map (relProd p (fun ω => U ω - V ω)) p Prod.fst
      (relProd_marg_fst p (fun ω => U ω - V ω)) (fun ω => if U ω - V ω = s then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    exact h
  -- conditional law of the relative product given the first coordinate
  have hcond : ∀ s, 0 < pmass p.mass (fun ω => U ω - V ω) s →
      pmass (relProd p (fun ω => U ω - V ω)).mass (fun w => U w.1 - V w.1) s *
        ent (condLaw (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 - V w.1) s)
          (fun w => U w.1 + V w.2) =
      pmass p.mass (fun ω => U ω - V ω) s *
        ent ((condLaw p (fun ω => U ω - V ω) s).prod (condLaw p (fun ω => U ω - V ω) s))
          (fun w => U w.1 + U w.2) := by
    intro s hs
    rw [hw s]
    congr 1
    rw [ent_congr_law _ ((condLaw p (fun ω => U ω - V ω) s).prod
      (condLaw p (fun ω => U ω - V ω) s)) (fun w => ?_)]
    · refine ent_congr_supp _ _ _ fun w w' hw1 hw2 => ?_
      have k : ∀ w : Ω × Ω, 0 < ((condLaw p (fun ω => U ω - V ω) s).prod
          (condLaw p (fun ω => U ω - V ω) s)).mass w → U w.1 + V w.2 = U w.1 + U w.2 - s :=
        fun w hw => by
          have h2 := hc s hs w.2 (Law.prod_pos hw).2
          rw [← h2]; abel
      rw [k w hw1, k w' hw2]
      exact sub_left_inj
    · rw [condLaw_mass _ _ (by rw [hw s]; exact hs)]
      change _ = (condLaw p _ s).mass w.1 * (condLaw p _ s).mass w.2
      rw [condLaw_mass p _ hs, condLaw_mass p _ hs, hw s]
      change (if U w.1 - V w.1 = s then (if U w.1 - V w.1 = U w.2 - V w.2 then
        p.mass w.1 * p.mass w.2 / atom p (fun ω => U ω - V ω) w.1 else 0) /
          pmass p.mass (fun ω => U ω - V ω) s else 0) = _
      by_cases h1 : U w.1 - V w.1 = s
      · rw [ite_eq_left h1, ite_eq_left h1, atom_eq_pmass]
        simp only [h1]
        by_cases h2 : U w.2 - V w.2 = s
        · rw [ite_eq_left h2.symm, ite_eq_left h2]; field_simp
        · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]; simp
      · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
  have hper : ∀ s, pmass p.mass (fun ω => U ω - V ω) s *
      (differenceEntropy ((condLaw p (fun ω => U ω - V ω) s).map U) -
        quotientEntropy ((condLaw p (fun ω => U ω - V ω) s).map U) ⊥) ≤
      2 * (pmass (relProd p (fun ω => U ω - V ω)).mass (fun w => U w.1 - V w.1) s *
        ent (condLaw (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 - V w.1) s)
          (fun w => U w.1 + V w.2)) -
      2 * (pmass p.mass (fun ω => U ω - V ω) s * ent (condLaw p (fun ω => U ω - V ω) s) U) := by
    intro s
    rcases (pmass_nonneg p (fun ω => U ω - V ω) s).lt_or_eq with hs | hs
    · rw [hcond s hs, differenceEntropy_map, ← ent_id_eq_quotientEntropy, ← ent_eq_map]
      have := delta_le_sum (condLaw p (fun ω => U ω - V ω) s) U
      nlinarith
    · rw [hw s, ← hs]; simp
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hper s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have c1 := ent_chain (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 + V w.2)
    (fun w => U w.1 - V w.1)
  have c2 := ent_chain p U (fun ω => U ω - V ω)
  have m1 : ent (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 - V w.1) =
      ent p (fun ω => U ω - V ω) := ent_relProd_fst p _ (fun ω => U ω - V ω)
  have s1 := ent_pair_le (relProd p (fun ω => U ω - V ω)) (fun w => U w.1 + V w.2)
    (fun w => U w.1 - V w.1)
  have j : ent p (fun ω => (U ω, U ω - V ω)) = ent p (fun ω => (U ω, V ω)) :=
    ent_congr _ _ _ fun ω ω' => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact ⟨h1, sub_right_injective h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2]⟩
  have core := bsg_core p U V
  unfold condDelta
  linarith

/-- If every atom of `X` on the support has mass at most `2^{-m}`, then `H(X) ≥ m`. -/
theorem le_ent_of_atom_le {α : Type} (p : Law Ω) (X : Ω → α) (m : ℝ)
    (h : ∀ ω, 0 < p.mass ω → atom p X ω ≤ (2 : ℝ) ^ (-m)) : m ≤ ent p X := by
  have hb : bits ((2 : ℝ) ^ (-m)) = -m := by
    unfold bits
    rw [Real.log_rpow two_pos, mul_div_assoc, div_self log_two_pos'.ne', mul_one]
  have hle : ∑ ω, p.mass ω * bits (atom p X ω) ≤ ∑ ω, p.mass ω * (-m) :=
    Finset.sum_le_sum fun ω _ => by
      rcases (p.nonneg ω).lt_or_eq with hp | hp
      · exact mul_le_mul_of_nonneg_left (hb ▸ bits_le_bits (atom_pos p X hp) (h ω hp)) hp.le
      · rw [← hp]; simp
  rw [← Finset.sum_mul, p.total, one_mul] at hle
  unfold ent
  linarith

/-- The printed `blocks` estimate, keeping the last two block sums dependent: if
`H(Y₁ + Y₂), H(Y₁), H(Y₂) ≤ d` and every atom of `(Y₁, Y₂)` is at most `2^{d - 3 d_a}`, then
`H(Y₁, Y₂) ≥ 2d - 3e` and `Δ(Y₁ | Y₁ + Y₂) ≤ 18 e` with `e = d - d_a`. -/
theorem blocks_noise (p : Law Ω) (Y₁ Y₂ : Ω → G) (d da : ℝ)
    (hS : ent p (fun ω => Y₁ ω + Y₂ ω) ≤ d) (h₁ : ent p Y₁ ≤ d) (h₂ : ent p Y₂ ≤ d)
    (hatom : ∀ ω, 0 < p.mass ω → atom p (fun ω => (Y₁ ω, Y₂ ω)) ω ≤ (2 : ℝ) ^ (d - 3 * da)) :
    2 * d - 3 * (d - da) ≤ ent p (fun ω => (Y₁ ω, Y₂ ω)) ∧
      condDelta p Y₁ (fun ω => Y₁ ω + Y₂ ω) ≤ 18 * (d - da) := by
  have hj := le_ent_of_atom_le p (fun ω => (Y₁ ω, Y₂ ω)) (3 * da - d)
    (fun ω hp => by rw [neg_sub]; exact hatom ω hp)
  have h := bsg p Y₁ (fun ω => -Y₂ ω)
  have f : (fun ω => Y₁ ω - -Y₂ ω) = fun ω => Y₁ ω + Y₂ ω := funext fun ω => sub_neg_eq_add _ _
  have j : ent p (fun ω => (Y₁ ω, -Y₂ ω)) = ent p (fun ω => (Y₁ ω, Y₂ ω)) :=
    ent_congr _ _ _ fun ω ω' => by simp only [Prod.mk.injEq, neg_inj]
  rw [f, j, ent_neg] at h
  exact ⟨by linarith, by linarith⟩

end Blocks

end ApproximateDuality
