/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Fuel
public import HadamardCount.Listing.Program.EliminationFuelQuota

/-!
# The certificate check accepts a certified plan

`certify_goodRun`: with enough fuel, the certificate check accepts a certified pivot plan
whose denominator and coefficients have absolute value at most `U`, when the entries of `G`
have absolute value at most `B` and `(m + 1)(U + 1)(B + 1) ≤ 2^w` for the word size `w`.
`certifiedPlan_at_bits_of_small_run` concludes that when Bareiss elimination returns such a
plan with enough fuel, the plan field of `certifiedPlanAtBits` contains that plan.
-/

public section


namespace HadamardCount.Listing.Bareiss
open Elimination

/-- `p` returns a fixed value and spends a fixed amount of fuel whenever it starts with at least
that amount. -/
private def Accepts {α : Type} (p : FuelM α) : Prop := ∃ v c, Exactly p c v

private theorem acceptsPure {α : Type} (v : α) : Accepts (pure v : FuelM α) :=
    ⟨v,0,Exactly.pure _⟩

private theorem acceptsInstr {α : Type} (k : ℕ) (f : Unit → Option α) (v : α) (h :
    f ()=some v) :
    Accepts (instr k f) := ⟨v,k,Exactly.instr k f v h⟩

private theorem acceptsBind {α β : Type} {p : FuelM α} {f : α → FuelM β}
    (hp : Accepts p) (hf : ∀ a, Accepts (f a)) : Accepts (p >>= f) := by
  obtain ⟨a,c,ha⟩:=hp
  obtain ⟨u,d,hu⟩:=hf a
  exact ⟨u,c+d,ha.bind hu⟩

private theorem acceptsCheck {P : Prop} [Decidable P] (h : P) : Accepts (checkP P) := by
  unfold checkP
  exact acceptsInstr _ _ (PLift.up h) (by rw [dite_eq_left h])

private theorem acceptsTracked (b c : ℕ) (f : Unit→ℤ) (h : (f ()).natAbs≤2^b) :
    Accepts (tracked b c f) := by
  unfold tracked
  exact acceptsInstr _ _ (⟨⟨f (),h⟩,rfl⟩ : TrackedWord b (f ())) (by simp [h])

private theorem acceptsAdd {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y)
    (h : (x+y).natAbs≤2^b) : Accepts (addV u v) := by
  unfold addV
  apply acceptsBind (acceptsTracked _ _ _ (by simpa only [u.2,v.2] using h))
  intro z; exact acceptsPure _

private theorem acceptsMul {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y)
    (h : (x*y).natAbs≤2^b) : Accepts (mulV u v) := by
  unfold mulV
  apply acceptsBind (acceptsTracked _ _ _ (by simpa only [u.2,v.2] using h))
  intro z; exact acceptsPure _

private theorem acceptsEqual {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y)
    (h : x=y) : Accepts (checkEqual u v) := by
  unfold checkEqual
  apply acceptsBind (acceptsCheck (u.2.trans (h.trans v.2.symm)))
  intro z; exact acceptsPure _

private theorem acceptsAll (k : ℕ) (P : Fin k→Prop) (get : (i : Fin k) → FuelM (PLift (P i)))
    (h : ∀ i, Accepts (get i)) : Accepts (checkAll k P get) := by
  induction k with
  | zero => exact acceptsPure _
  | succ k ih =>
    unfold checkAll
    apply acceptsBind (acceptsInstr _ _ () rfl); intro _
    apply acceptsBind (h 0); intro _
    apply acceptsBind (ih (fun i => P i.succ) (fun i => get i.succ) (fun i => h i.succ))
    intro _; exact acceptsPure _

/-- A dot product of `k` terms of absolute value at most `T` is accepted when `k T ≤ 2^b`, since
`k T` bounds every partial sum of its right fold without cancellation. -/
private theorem acceptsDot {b : ℕ} (k T : ℕ) (f : Fin k→ℤ)
    (get : (i : Fin k) → FuelM (TrackedWord b (f i))) (hget : ∀ i, Accepts (get i))
    (hbound : ∀ i, (f i).natAbs≤T) (hw : k*T≤2^b) :
    Accepts (dotSum k f get) := by
  induction k with
  | zero => exact acceptsPure _
  | succ k ih =>
    have hw' : k*T≤2^b := (Nat.mul_le_mul_right T (Nat.le_succ k)).trans hw
    have hs : (f 0+∑ i : Fin k,f i.succ).natAbs≤2^b := by
      calc
        _ ≤ (f 0).natAbs+(∑ i : Fin k,f i.succ).natAbs := Int.natAbs_add_le ..
        _ ≤ (f 0).natAbs+∑ i : Fin k,(f i.succ).natAbs :=
          Nat.add_le_add_left (Int.natAbs_sum_le _ _) _
        _ ≤ T+∑ _i : Fin k,T :=
          Nat.add_le_add (hbound 0) (Finset.sum_le_sum (fun i _ => hbound i.succ))
        _ = (k+1)*T := by simp [Nat.succ_mul,Nat.add_comm]
        _ ≤ _ := hw
    unfold dotSum
    apply acceptsBind (acceptsInstr _ _ () rfl); intro _
    apply acceptsBind (hget 0); intro a
    apply acceptsBind (ih (fun i => f i.succ) (fun i => get i.succ) (fun i => hget i.succ)
      (fun i => hbound i.succ) hw'); intro z
    apply acceptsBind (acceptsAdd a z hs); intro _
    exact acceptsPure _

theorem certify_goodRun {m w : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m w)
    (hC : A.plan.Certified n G) (U B : ℕ) (hden : A.den.val.natAbs≤U)
    (hc : ∀ i a, (A.plan.coeff i a).natAbs≤U) (hg : ∀ i j, (G i j).natAbs≤B)
    (hw : (m+1)*(U+1)*(B+1)≤2^w) : GoodRun (certify n G A) ⟨hC⟩ := by
  have hB : B≤2^w := (Nat.le_succ B).trans ((Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos U))).trans hw)
  have hP : U*B≤2^w := by
    apply le_trans _ hw
    exact Nat.mul_le_mul ((Nat.le_succ U).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
      (Nat.le_succ B)
  have hlen : A.plan.r≤m := A.short
  have hQ : A.plan.r*(U*B)≤2^w := by
    apply le_trans _ hw
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hlen.trans (Nat.le_succ m)) (Nat.le_succ U))
      (Nat.le_succ B)
  have term (i j : Fin m) (a : Fin A.plan.r) :
      (A.plan.coeff i a*G (A.plan.row a) j).natAbs≤U*B := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hc i a) (hg _ _)
  have H : Accepts (certify n G A) := by
    unfold certify
    apply acceptsBind (acceptsCheck hC.1); intro _
    apply acceptsBind (acceptsCheck hC.2.1); intro _
    apply acceptsBind
    · apply acceptsAll; intro i; apply acceptsAll; intro j
      have h : A.plan.row i=A.plan.row j → i=j := fun hij => hC.2.2.1 hij
      exact acceptsInstr _ _ (PLift.up h) (by rw [dite_eq_left h])
    intro _
    apply acceptsBind
    · apply acceptsAll; intro i; apply acceptsAll; intro j
      apply acceptsBind (acceptsInstr _ _ (⟨A.den,rfl⟩ : TrackedWord w A.plan.den) rfl); intro den
      apply acceptsBind (acceptsTracked _ _ _ ((hg i j).trans hB)); intro gij
      apply acceptsBind (acceptsMul den gij (by
        rw [Int.natAbs_mul]; exact (Nat.mul_le_mul hden (hg i j)).trans hP)); intro left
      apply acceptsBind
      · apply acceptsDot (T:=U*B) (hbound:=term i j) (hw:=hQ)
        intro a
        apply acceptsBind (acceptsInstr _ _ (⟨A.coeff[finProdFinEquiv (i,a)],rfl⟩ :
          TrackedWord w (A.plan.coeff i a)) rfl)
        intro c
        apply acceptsBind (acceptsTracked _ _ _ ((hg _ _).trans hB)); intro g
        exact acceptsMul c g ((term i j a).trans hP)
      intro right; exact acceptsEqual left right (hC.2.2.2 i j)
    intro _; exact acceptsPure _
  obtain ⟨v,c,hv⟩ := H
  exact ⟨c,fun g h => (hv g h).1.trans (congrArg some (Subsingleton.elim _ _))⟩


/-- Suppose Bareiss elimination returns a certified plan with enough fuel. Let `U` bound
the absolute values of its denominator and coefficients, and let `B` bound the absolute
values of the entries of `G`. If `(m + 1)(U + 1)(B + 1) ≤ 2^(coeffBits m n b)`, the plan
field of `certifiedPlanAtBits n b G` contains that plan. -/
theorem certifiedPlan_at_bits_of_small_run {m : ℕ} (n b : ℕ) (G : ZMat m m)
    (A : BareissRun m (coeffBits m n b)) (hprop : GoodRun (propose (coeffBits m n b) n G) A)
    (hC : A.plan.Certified n G) (U B : ℕ) (hden : A.den.val.natAbs≤U)
    (hc : ∀ i a, (A.plan.coeff i a).natAbs≤U) (hg : ∀ i j, (G i j).natAbs≤B)
    (hw : (m+1)*(U+1)*(B+1)≤2^(coeffBits m n b)) :
    (certifiedPlanAtBits n b G).plan=some A.plan :=
  candidate_returned G A hC hprop (certify_goodRun n G A hC U B hden hc hg hw)

end HadamardCount.Listing.Bareiss
