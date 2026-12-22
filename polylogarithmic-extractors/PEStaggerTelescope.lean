module

public import PEStaggerContradiction

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag
open PolylogExtractors.Cuts renaming State → LowPart

/-! # Conditioning on a heavy realization of the column -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β : Type} [Fintype Ω]

/-- Condition on an event of probability above 2^(-b). -/
theorem condition_event (q : Law Ω) (E : Ω → Prop) {b : ℕ}
    (h : 1/(2:ℝ)^b < mean q (fun x => flag (E x))) :
    ∃ p : Law Ω, (∀ x, 0 < p.mass x → E x) ∧
      ∀ x, p.mass x ≤ 2^b * q.mass x := by
  let m := mean q (fun x => flag (E x))
  have hm : 0 < m := lt_trans (by positivity) h
  let p : Law Ω :=
    { mass := fun x => (q.mass x * flag (E x)) / m
      nonneg := fun x => div_nonneg (mul_nonneg (q.nonneg _) (flag_nonneg _)) hm.le
      total := by rw [← sum_div]; exact div_self hm.ne' }
  refine ⟨p, fun x hx => ?_, fun x => ?_⟩
  · by_contra e
    simp [p,flag,e] at hx
  · have hb : 1 ≤ (2:ℝ)^b * m := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp h.le
    change q.mass x * flag (E x) / m ≤ _
    rw [div_le_iff₀ hm, mul_right_comm, mul_comm _ (q.mass x)]
    exact mul_le_mul_of_nonneg_left ((flag_le_one _).trans hb) (q.nonneg _)

theorem mean_dominated {p q : Law Ω} {C : ℝ}
    (h : ∀ x, p.mass x ≤ C * q.mass x) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    mean p f ≤ C * mean q f := by
  rw [mean, mean, mul_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (h x) (hf x)).trans_eq (mul_assoc _ _ _)

/-- Heavy answers in each history have total conditional entropy at most
the logarithm of the reciprocal threshold, under the exceptional law. -/
theorem heavy_entropy [Fintype α] (p q : Law Ω) (X : Ω → α) (W : Ω → β)
    {j : ℕ} (h : ∀ x, 0 < p.mass x → 1/(2:ℝ)^j < prob q X W x) :
    givenH p X W ≤ j := by
  have ok : ∀ x, 0 < p.mass x → 0 < prediction q X W x (X x) :=
    fun x hx => by rw [prediction_actual]; exact lt_trans (by positivity) (h x hx)
  have c := estimate p X (prediction_valid q X W W (Gives.refl W))
    (w := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one) ok
  simp only [one_mul, prediction_actual, mean_sub, mean_surprise] at c
  have cl : givenH p X W ≤ mean p (surprise q X W) := by
    apply sub_nonneg.mp
    exact le_trans (sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (penalty_nonneg _)) c
  refine cl.trans ?_
  conv_rhs => rw [← mean_const p (j:ℝ)]
  refine mean_mono fun x hx => ?_
  have e := bits_le_bits (by positivity) (h x hx).le
  rw [bits_div (by norm_num) (by positivity), bits_one, bits_two_pow, zero_sub] at e
  exact neg_le.mp e

theorem entropy_of_ratio [Fintype α] (p : Law Ω) (q : Law α) (X : Ω → α) {b u : ℕ}
    (h : ∀ x, p.mass x ≤ 2^b * (q.mass (X x) / 2^u)) :
    ent p X + (u:ℝ) - b ≤ ent p id ∧
    ∀ k : ℕ, (∀ a, q.mass a ≤ 1/2^k) → (k:ℝ) + u - b ≤ ent p id := by
  have pos (x : Ω) (hx : 0 < p.mass x) : 0 < q.mass (X x) := by
    by_contra! h0
    have e := le_antisymm h0 (q.nonneg _)
    have hi := h x
    rw [e, zero_div, mul_zero] at hi
    exact hx.not_ge hi
  have h₀ : mean p (fun x => -bits (q.mass (X x))) + (u:ℝ) - b ≤ ent p id := by
    have he : ent p id = mean p (fun x => -bits (p.mass x)) := by
      rw [ent_id, mean]; simp only [mul_neg, sum_neg_distrib]
    rw [he, ← mean_const p (u:ℝ), ← mean_const p (b:ℝ), ← mean_add, ← mean_sub]
    refine mean_mono fun x hx => ?_
    have hi := bits_le_bits hx (h x)
    rw [bits_mul_pos (by positivity) (div_pos (pos x hx) (by positivity)),
      bits_div (pos x hx) (by positivity), bits_two_pow, bits_two_pow] at hi
    linarith only [hi]
  constructor
  · have hu (a : α) : pmass q.mass id a = q.mass a := by simp [pmass]
    have he := ent_le_cross p X q.mass id q.nonneg q.total.le
      (fun x hx => (pos x hx).trans_eq (hu _).symm)
    simp only [hu] at he
    refine le_trans (sub_le_sub (add_le_add he le_rfl) le_rfl) ?_
    simpa only [mean,mul_neg,sum_neg_distrib] using h₀
  · intro k hk
    have h₁ : (k:ℝ) ≤ mean p (fun x => -bits (q.mass (X x))) := by
      rw [← mean_const p (k:ℝ)]
      refine mean_mono fun x hx => ?_
      have he := bits_le_bits (pos x hx) (hk (X x))
      rw [bits_div (by norm_num) (by positivity), bits_one, bits_two_pow, zero_sub] at he
      exact le_neg.mpr he
    linarith only [h₀,h₁]

end PolylogExtractors.Stagger.Info

end

/-! ## Product law of the table and the two seeds -/

section

namespace PolylogExtractors.Stagger
open ApproximateDuality Finset Info
open Classical

variable {r l M d : ℕ}

theorem card_highs (r : ℕ) : Fintype.card (Fin r → High) = 2^(12*r) := by
  rw [Fintype.card_fun, high_card, Fintype.card_fin, pow_mul]

theorem card_deck (r d : ℕ) : Fintype.card (Deck r d) = 2^(12*r+d) := by
  rw [Fintype.card_prod, card_highs, TV.card, pow_add]

/-- Table law `q` extended by independent uniform coarse offsets and walk coins. -/
@[expose] def original (d : ℕ) (q : Law (Table r l M)) : Law (World r l M d) where
  mass x := q.mass x.1 / 2^(12*r+d)
  nonneg x := div_nonneg (q.nonneg _) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, card_deck, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (show (2:ℝ)^(12*r+d) ≠ 0 by positivity)]
    exact q.total

theorem original_mean (q : Law (Table r l M)) (f : World r l M d → ℝ) :
    mean (original d q) f = mean q (fun x => avg fun y : Deck r d => f (x,y)) := by
  rw [mean, mean, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [original, avg, card_deck, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
  ring

/-- A short description by the table and both seeds still recovers the
entire outcome under the conditioned law. -/
theorem input_entropy (pick : Word d → Fin r → LowPart l) (p : Law (World r l M d)) :
    ent p id - (12*r+d:ℕ) ≤ givenH p (tableDraw M pick).array (tableDraw M pick).allStarts := by
  let a := tableDraw M pick
  have hw : ent p (join a.array a.allStarts) = ent p id := by
    apply ent_congr p
    intro x y
    simp [a, tableDraw, Draw.allStarts, join, Prod.ext_iff, and_comm]
  have hs : ent p a.allStarts ≤ ((12*r+d:ℕ):ℝ) :=
    entropy_size p (show Fintype.card (Word d × (Fin r → High)) = 2^(12*r+d) by
      rw [Fintype.card_prod, TV.card, card_highs, pow_add, mul_comm]) a.allStarts
  change _ ≤ ent p (join a.array a.allStarts) - ent p a.allStarts
  rw [hw]
  exact sub_le_sub_left hs _

theorem coarse_entropy (pick : Word d → Fin r → LowPart l) (p : Law (World r l M d)) :
    ent p id - (ent p (tableDraw M pick).array + d) ≤
      givenH p (tableDraw M pick).high (tableDraw M pick).side := by
  let a := tableDraw M pick
  have hw : ent p (join a.high a.side) = ent p id := by
    apply ent_congr p
    intro x y
    simp only [a, tableDraw, Draw.side, join, id_eq, Prod.ext_iff]
    tauto
  have hs : ent p a.side ≤ ent p a.array + d :=
    (ent_pair_le p a.array a.coins).trans
      (add_le_add le_rfl (entropy_size p (TV.card d) a.coins))
  change _ ≤ ent p (join a.high a.side) - ent p a.side
  rw [hw]
  exact sub_le_sub_left hs _

end PolylogExtractors.Stagger

end

/-! ## Writing the table test as an average over both seeds -/

section

namespace PolylogExtractors.Stagger
open Info ApproximateDuality
open Classical

variable {r l M d k b : ℕ} (pick : Word d → Fin r → LowPart l)
  (T : Word (tableBits r d) → Word (M*(r*128)) → ℝ)

/-- Apply the test after reassembling the offset and hash seeds. -/
@[expose] def tableTest (v : Word d × (Fin r → High)) (u : Word (hashBits r)) :=
  T ((layout r d).symm ((v.2,v.1),u))

theorem tableTest_eq (q : Law (Table r l M)) :
    let a := tableDraw M pick
    mean q (test (tableRead M pick) T) =
      mean (original d q) fun x => avg fun u =>
        tableTest T (a.allStarts x) u (Strip.pack fun t =>
          hashColumn r u (a.column t x)) - avg (tableTest T (a.allStarts x) u) := by
  dsimp only
  rw [original_mean]
  refine mean_congr fun x _ => ?_
  rw [test, ← Avg.reindex (layout r d).symm, Avg.product]
  refine Avg.cong fun z => Avg.cong fun u => ?_
  simp only [tableRead, Equiv.apply_symm_apply]
  rfl

end PolylogExtractors.Stagger

end

/-! ## Conditional heavy-atom probability for a staggered column -/

section

namespace PolylogExtractors.Stagger
open ApproximateDuality Finset Info
open Classical

variable {r l M d b : ℕ} (pick : Word d → Fin r → LowPart l)

variable (q : Law (Table r l M))

theorem sparse_original (h : SparseSampler pick b)
    (U : World r l M d → Fin r → Finset (LowPart l))
    (hu : Gives (join (tableDraw M pick).array (tableDraw M pick).high) U)
    (hs : ∀ x i, 2^36 * (U x i).card ≤ 2^l) :
    mean (original d q) (fun x => flag (r ≤ 16 * (tableDraw M pick).visits U x)) ≤
      1 / 2^(b+6) := by
  rw [original_mean]
  conv_rhs => rw [← mean_const q (1 / (2:ℝ)^(b+6))]
  refine mean_mono fun x _ => ?_
  rw [Avg.product]
  refine Avg.le fun c => ?_
  have e (z : Word d) : U (x,c,z) = U (x,c,0) := hu rfl
  refine le_trans (le_of_eq (Avg.cong fun z => ?_)) (h (U (x,c,0)) (hs _))
  simp only [Draw.visits, tableDraw, e, flag]

theorem exceptional_health {k : ℕ} (pick_ok : SparseSampler pick b)
    (hB : (b:ℝ) ≤ allowance r) (hK : (volume r l M:ℝ) - k ≤ shortfall r l M)
    (hq : ∀ x, q.mass x ≤ 1/2^k)
    (p : Law (World r l M d)) (h : ∀ x, p.mass x ≤ 2^b * (original d q).mass x) :
    (tableDraw M pick).Healthy p := by
  let a := tableDraw M pick
  have e : ent p a.array + ((12*r+d:ℕ):ℝ) - b ≤ ent p id ∧
      ∀ k : ℕ, (∀ x, q.mass x ≤ 1 / 2^k) → (k:ℝ) + ((12*r+d:ℕ):ℝ) - b ≤ ent p id :=
    entropy_of_ratio p q a.array h
  have hi := input_entropy pick p
  have hc := coarse_entropy pick p
  constructor
  · linarith only [hB,hK,hi,e.2 k hq]
  · linarith only [hB,hi,e.1]
  · have ee := e.1
    push_cast at ee
    linarith only [hB,hc,ee]
  · intro U hu hs
    refine (mean_dominated h (fun _ => flag_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sparse_original pick q pick_ok U hu hs)
      (by positivity)).trans ?_
    rw [pow_add, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
    norm_num

theorem heavy_probability {k j : ℕ} (hr : 0 < r) (hl : 36 ≤ l)
    (hm : M ≤ 2*(4096*2^l)) (pick_ok : SparseSampler pick b)
    (hB : (b:ℝ) ≤ allowance r) (hK : (volume r l M:ℝ) - k ≤ shortfall r l M)
    (hq : ∀ x, q.mass x ≤ 1/2^k) (hj : j ≤ 180*r) (t : Fin M) :
    let a := tableDraw M pick
    mean (original d q) (fun x =>
      flag (1/2^j < prob (original d q) (a.column t) (a.history t) x)) ≤ 1/2^b := by
  dsimp only
  by_contra! h
  obtain ⟨p,hp,hdom⟩ := condition_event _ _ h
  have hh := exceptional_health pick q pick_ok hB hK hq p hdom
  have hc := heavy_entropy p (original d q) (tableDraw M pick |>.column t)
    (tableDraw M pick |>.history t) hp
  exact (tableDraw M pick).impossible p t hr hl hm hh
    (hc.trans (by exact_mod_cast hj))

end PolylogExtractors.Stagger

end

/-! ## Hybrid test for a shared column seed -/

section

namespace PolylogExtractors.Stagger.Hybrid
open ApproximateDuality Info

variable {Ω α β : Type} {s h M : ℕ}

/-- An extra random coordinate and the t-th dummy letter may trade places. -/
@[expose] def swapAt (t : Fin M) : Equiv.Perm (Word h × (Fin M → Word h)) where
  toFun p := (p.2 t, Function.update p.2 t p.1)
  invFun p := (p.2 t, Function.update p.2 t p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem fresh (t : Fin M) (f : (Fin M → Word h) → ℝ) :
    avg f = avg fun z => avg fun u => f (Function.update u t z) := by
  let F : Word h × (Fin M → Word h) → ℝ := fun p => f p.2
  have e := Avg.reindex (swapAt t) F
  rw [Avg.product, Avg.product] at e
  exact (Avg.const (X := Word h) (avg f)).symm.trans e.symm

variable (Y : Fin M → Ω → α) (B : Ω → β) (E : Word s → α → Word h)
    (T : β → Word s → Word (M*h) → ℝ)

/-- Earlier source blocks and the side information available at position `t`. -/
@[expose] def past (t : Fin M) (x : Ω) : (Fin t.val → α) × β :=
  (fun i => Y ⟨i.val,i.isLt.trans t.isLt⟩ x, B x)

/-- Mean test value with seeded outputs before `i` and uniform blocks thereafter. -/
@[expose] def stage (i : ℕ) (x : Ω) :=
  avg fun r => avg fun u : Fin M → Word h =>
    T (B x) r (Strip.pack fun j => if j.val < i then E r (Y j x) else u j)

/-- Test a proposed block at `t` using the fixed past and uniform future blocks. -/
@[expose] def trial (t : Fin M) (w : (Fin t.val → α) × β) (r : Word s) (z : Word h) :=
  avg fun u : Fin M → Word h =>
    T w.2 r (Strip.pack fun j : Fin M =>
      if hj : j.val < t.val then E r (w.1 ⟨j.val,hj⟩) else if j = t then z else u j)

theorem after_eq (t : Fin M) (x : Ω) :
    stage Y B E T (t.val+1) x =
      avg fun r => trial E T t (past Y B t x) r (E r (Y t x)) := by
  refine Avg.cong fun r => Avg.cong fun u => ?_
  refine congrArg (T (B x) r) (congrArg Strip.pack ?_)
  funext j
  by_cases e : j = t
  · subst j
    simp
  · have hj : j.val ≠ t.val := fun h => e (Fin.ext h)
    by_cases hj' : j.val < t.val
    · rw [ite_eq_left (by omega), dite_eq_left hj']
      rfl
    · rw [ite_eq_right (by omega), dite_eq_right hj', ite_eq_right e]

theorem before_eq (t : Fin M) (x : Ω) :
    stage Y B E T t.val x =
      avg fun r => avg (trial E T t (past Y B t x) r) := by
  refine Avg.cong fun r => ?_
  rw [fresh t]
  refine Avg.cong fun z => Avg.cong fun u => ?_
  refine congrArg (T (B x) r) (congrArg Strip.pack ?_)
  funext j
  by_cases hj : j.val < t.val
  · rw [ite_eq_left hj, dite_eq_left hj]
    rfl
  · rw [ite_eq_right hj, dite_eq_right hj]
    by_cases e : j = t <;> simp [e]

theorem increment (t : Fin M) (x : Ω) :
    stage Y B E T (t.val+1) x - stage Y B E T t.val x =
      test E (trial E T t (past Y B t x)) (Y t x) := by
  rw [after_eq, before_eq, test, Avg.sub]

theorem trial_bounds (hT : ∀ b r z, 0 ≤ T b r z ∧ T b r z ≤ 1)
    (t : Fin M) (w : (Fin t.val → α) × β) (r : Word s) (z : Word h) :
    0 ≤ trial E T t w r z ∧ trial E T t w r z ≤ 1 :=
  ⟨Avg.nonneg fun _ => (hT _ _ _).1, Avg.le fun _ => (hT _ _ _).2⟩

end PolylogExtractors.Stagger.Hybrid

end

/-! ## Reusing the same seed across all staggered columns -/

section

namespace PolylogExtractors.Stagger.Hybrid
open ApproximateDuality Info
open Classical

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β] {s h M k : ℕ}
  (p : Law Ω) (Y : Fin M → Ω → α) (B : Ω → β) {E : Word s → α → Word h}
  (T : β → Word s → Word (M*h) → ℝ) {δ ε : ℝ}

theorem step_bound (hd : 0 ≤ δ) (he : Tested E k δ)
    (hT : ∀ b r z, 0 ≤ T b r z ∧ T b r z ≤ 1)
    (t : Fin M)
    (hp : mean p (fun x => flag (1/2^(k+1) < prob p (Y t) (past Y B t) x)) ≤ ε) :
    mean p (stage Y B E T (t.val+1)) - mean p (stage Y B E T t.val) ≤ δ+2*ε := by
  rw [← mean_sub]
  simp_rw [increment]
  let f := fun w => test E (trial E T t w)
  have hl : ∀ w x, f w x ≤ 1 := fun w x => test_le E _ (trial_bounds E T hT t w) x
  have hv : ∀ w (q : Law α), Source q.mass k → mean q (f w) ≤ δ :=
    fun w q hq => he q hq _ (trial_bounds E T hT t w)
  exact (trim_given p (Y t) (past Y B t) hd f hl hv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp zero_le_two))

theorem telescope (hd : 0 ≤ δ) (he : Tested E k δ)
    (hT : ∀ b r z, 0 ≤ T b r z ∧ T b r z ≤ 1)
    (hp : ∀ t, mean p (fun x => flag (1/2^(k+1) < prob p (Y t) (past Y B t) x)) ≤ ε)
    (i : ℕ) (hi : i ≤ M) :
    mean p (stage Y B E T i) - mean p (stage Y B E T 0) ≤ i*(δ+2*ε) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := step_bound p Y B T hd he hT ⟨i,hi⟩ (hp _)
    change mean p (stage Y B E T (i+1)) - mean p (stage Y B E T i) ≤ δ+2*ε at hs
    rw [Nat.cast_succ, add_mul, one_mul]
    have ht := add_le_add (ih (Nat.le_of_succ_le hi)) hs
    rw [add_comm (_ - _) (_ - _), sub_add_sub_cancel] at ht
    exact ht

end PolylogExtractors.Stagger.Hybrid

end
