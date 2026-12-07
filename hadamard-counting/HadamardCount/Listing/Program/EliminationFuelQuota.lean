/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationFuel
import HadamardCount.Listing.Program.EliminationFuelLoops
public import HadamardCount.Listing.Program.ListingElimination

/-!
# The fuel quota suffices

Fuel bounds for the certificate check (`certificateCharge`), and
`proposeAndCertify_hasCost`: Bareiss elimination with the certificate check spends at most
`64 (m + 2)^8 ≤ quota m n b` units of fuel on every input. So the quota never ends a run that
would succeed with more fuel: `goodRun_at_quota` and `candidate_returned` show that a pivot
plan that elimination and the check return with enough fuel is returned with the quota.
-/

public section

namespace HadamardCount.Listing.Elimination

/-- Fuel bound for `checkAll` over `k` checks each costing at most `t`. -/
@[expose] def testCharge (k t : ℕ) := k*(t+k+4)
/-- Fuel bound for `dotSum` over `k` terms each costing at most `t`. -/
@[expose] def dotCharge (k t : ℕ) := k*(t+k+7)

theorem checkAll_cost (k t : ℕ) (P : Fin k → Prop) (f : (i : Fin k) → FuelM (PLift (P i)))
    (h : ∀ i, HasCost (f i) t) : HasCost (checkAll k P f) (testCharge k t) := by
  induction k with
  | zero => simp only [checkAll,testCharge,Nat.zero_mul]; exact pure_cost _
  | succ k ih =>
    unfold checkAll
    apply HasCost.mono (bind_cost (instr_cost _ _) (fun _ => bind_cost (h 0) (fun h0 =>
      bind_cost (ih (fun i => P i.succ) (fun i => f i.succ) (fun i => h i.succ)) (fun _ =>
        pure_cost _))))
    unfold testCharge; simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]; omega

theorem addV_cost {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    HasCost (addV u v) 3 :=
  bind_cost (instr_cost _ 3) (fun _ => pure_cost _)

theorem mulV_cost {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    HasCost (mulV u v) 3 :=
  bind_cost (instr_cost _ 3) (fun _ => pure_cost _)

theorem dotSum_cost {b : ℕ} (k t : ℕ) (v : Fin k → ℤ)
    (f : (i : Fin k) → FuelM (TrackedWord b (v i)))
    (h : ∀ i, HasCost (f i) t) : HasCost (dotSum k v f) (dotCharge k t) := by
  induction k with
  | zero => simp only [dotSum,dotCharge,Nat.zero_mul]; exact pure_cost _
  | succ k ih =>
    unfold dotSum
    apply HasCost.mono (bind_cost (instr_cost _ _) (fun _ => bind_cost (h 0) (fun a =>
      bind_cost (ih (fun i => v i.succ) (fun i => f i.succ) (fun i => h i.succ)) (fun d =>
      bind_cost (addV_cost a d) (fun _ => pure_cost _)))))
    unfold dotCharge; simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]; omega

/-- Fuel bound for checking one `(i, j)` Gram equation during `certify`. -/
@[expose] def gramTestCharge (m : ℕ) := 1+(5+(3+(dotCharge m 14+2)))
/-- Fuel bound for the full certificate check `certify`. -/
@[expose] def certificateCharge (m : ℕ) :=
  2+(2+(testCharge m (testCharge m 7)+(testCharge m (testCharge m (gramTestCharge m))+0)))

theorem certify_cost {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    HasCost (certify n G A) (certificateCharge m) := by
  have hr : A.plan.r≤m := A.short
  unfold certify certificateCharge
  apply bind_cost (checkP_cost _)
  intro hd
  apply bind_cost (checkP_cost _)
  intro hn
  apply bind_cost
  · apply (checkAll_cost _ (testCharge A.plan.r 7) _ _ (fun i =>
      checkAll_cost _ 7 _ _ (fun j => instr_cost _ 7))).mono
    unfold testCharge; gcongr
  · intro hi
    apply bind_cost
    · apply checkAll_cost
      intro i
      apply checkAll_cost
      intro j
      unfold gramTestCharge
      apply bind_cost (instr_cost _ 1); intro den
      apply bind_cost (instr_cost _ 5); intro gij
      apply bind_cost (mulV_cost ..); intro left
      apply bind_cost
      · apply (dotSum_cost _ 14 _ _ (fun a =>
          bind_cost (instr_cost _ 5) (fun w => bind_cost (instr_cost _ 6) (fun x =>
            mulV_cost w x)))).mono
        unfold dotCharge; gcongr
      · intro right; exact bind_cost (checkP_cost _) (fun _ => pure_cost _)
    · intro _; exact pure_cost _

theorem proposeAndCertify_hasCost {m : ℕ} (n b w : ℕ) (G : ZMat m m) :
    HasCost (proposeAndCertify w n G) (quota m n b) := by
  unfold proposeAndCertify
  apply (bind_cost (propose_cost w n G) (fun A => bind_cost (certify_cost n G A) (fun _ =>
    pure_cost _))).mono
  calc
    _ ≤ 64*(m+2)^8 := by
      unfold proposeCharge schurCharge pivotCharge pivotTail tailCharge gaussJordanCharge gridCharge
        cells certificateCharge gramTestCharge dotCharge testCharge
      ring_nf
      omega
    _ ≤ quota m n b := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 8)

/-- If elimination and the certificate check, at the same word size, return a certified plan
with enough fuel, they return it with the quota; the program then never uses the full search
for lack of fuel. -/
theorem goodRun_at_quota {m : ℕ} (n b : ℕ) (G : ZMat m m)
    (a : {A : BareissRun m (coeffBits m n b) // A.plan.Certified n G})
    (h : GoodRun (proposeAndCertify (coeffBits m n b) n G) a) :
    (certifiedPlanAtBits n b G).plan=some a.val.plan := by
  have H := h.at_cost (proposeAndCertify_hasCost n b (coeffBits m n b) G)
  rw [certifiedPlanAtBits_plan,runWithFuel_eq,H]; rfl

theorem candidate_returned {m n b : ℕ} (G : ZMat m m)
    (A : BareissRun m (coeffBits m n b)) (hC : A.plan.Certified n G)
    (hP : GoodRun (propose (coeffBits m n b) n G) A)
    (hV : GoodRun (certify n G A) ⟨hC⟩) : (certifiedPlanAtBits n b G).plan=some A.plan := by
  apply goodRun_at_quota n b G ⟨A,hC⟩
  unfold proposeAndCertify
  let γ := {X : BareissRun m (coeffBits m n b) // X.plan.Certified n G}
  refine GoodRun.bind (f:=fun x => do
    let h ← certify n G x
    pure (⟨x,h.down⟩ : γ)) hP (propose_cost (coeffBits m n b) n G) ?_
  exact GoodRun.bind (f:=fun h : PLift (A.plan.Certified n G) => pure (⟨A,h.down⟩ : γ))
    hV (certify_cost n G A) (GoodRun.pure (⟨A,hC⟩ : γ))

end HadamardCount.Listing.Elimination
