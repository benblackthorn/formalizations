/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationCertificate
public import HadamardCount.Listing.Meter.MeterWidth

/-!
# Bareiss elimination with fuel

`certifiedPlan n G` runs Bareiss elimination and the certificate check
(`proposeAndCertify`) on `G` with the fuel `quota m n b = 64 (m + n + b + 2)^8` at
`b = gramBits G`. It returns a certified pivot plan, or nothing when a check fails or the
fuel runs out; the program then uses the full search. Its time is the setup allowance
`setup` plus the fuel spent times `(W+1)^2` at the elimination width `W = wordBits m n b`,
and its space is `arenaWords` plus the fuel spent, at `W+1` bits each, plus `setup`. The
same rules hold on every input. `certifiedPlan_sound` shows that a returned plan is
certified, `certifiedPlan_width` that its denominator and coefficients have absolute value
at most `2^coeffBits`, and `certifiedPlan_time` and `certifiedPlan_space` bound its time and
space by `timePoly` and `spacePoly`.
-/

public section


namespace HadamardCount.Listing.Elimination

/-- Bit width for elimination coefficients and certificate-check sums on parameters `m`, `n`,
`b`. -/
@[expose] def coeffBits (m n b : ℕ) := 4*(m+n+2)*(b+m+2)+4
/-- Fuel allowance supplied to Bareiss elimination and the certificate check. -/
@[expose] def quota (m n b : ℕ) := 64*(m+n+b+2)^8
/-- The elimination width for the fuel, addresses and input entries of width `b`. It also
holds the difference of two products of `Word (coeffBits m n b)` values before exact division. -/
@[expose] def wordBits (m n b : ℕ) := 64+quota m n b+4*coeffBits m n b+m+n+b
/-- Bit-time charge per unit of fuel at the elimination word width `wordBits m n b`. -/
@[expose] def wordCharge (m n b : ℕ) := (wordBits m n b+1)^2
/-- Setup bit-time and bit-space allowance for elimination on parameters `m`, `n`, `b`. -/
@[expose] def setup (m n b : ℕ) := 16*(m*n+m*m+2)*(b+2)^3+64
/-- Polynomial bit-time bound for Bareiss elimination and the certificate check. -/
@[expose] def timePoly (m n b : ℕ) := setup m n b+quota m n b*wordCharge m n b

/-- The words elimination holds at one time: the old and new condensation tables, the
augmented Gauss-Jordan tables, the pivot plan and its indices, the copy of the input,
address scratch and the state of every loop. Each table has at most `2m^2` words, and only
one table cell is computed at a time. The certificate check adds `O(2m + r)` loop states and
builds no list of its equations. -/
@[expose] def arenaWords (m n : ℕ) := 128*(m+n+2)^4
/-- Polynomial bit-space bound for Bareiss elimination and the certificate check. -/
@[expose] def spacePoly (m n b : ℕ) := (arenaWords m n+quota m n b)*(wordBits m n b+1)+setup m n b

/-- Outcome of Bareiss elimination and certificate checking: optional plan, time, and storage. -/
structure Result (m : ℕ) where
  /-- Certified pivot plan returned by elimination, or `none` on failure. -/
  plan : Option (Plan m)
  /-- Bit time charged to elimination and the certificate check. -/
  bitTime : ℕ
  /-- Peak bit storage charged to elimination and the certificate check. -/
  storage : ℕ

/-- Bareiss elimination and the certificate check run with the fuel `quota m n b`. The
definition is irreducible only to keep the elaborator from unfolding it; the kernel still
evaluates this body. -/
@[expose, irreducible] def runWithFuel {m : ℕ} (n b : ℕ) (G : ZMat m m) :
    Option {A : BareissRun m (coeffBits m n b) // A.plan.Certified n G} × Fin (quota m n b+1) :=
  (proposeAndCertify (coeffBits m n b) n G).run (quota m n b)

theorem runWithFuel_eq {m : ℕ} (n b : ℕ) (G : ZMat m m) :
    runWithFuel n b G = (proposeAndCertify (coeffBits m n b) n G).run (quota m n b) := by
  unfold runWithFuel; rfl

/-- Run Bareiss elimination and the certificate check on `G` at input bit width `b`, returning
the optional plan together with bit-time and bit-storage charges. -/
@[expose] def certifiedPlanAtBits {m : ℕ} (n b : ℕ) (G : ZMat m m) : Result m :=
  let seen := runWithFuel n b G
  ⟨seen.1.map (fun A => A.val.plan),
    setup m n b+(quota m n b - seen.2.val)*wordCharge m n b,
    (arenaWords m n+(quota m n b-seen.2.val))*(wordBits m n b+1)+setup m n b⟩

theorem certifiedPlanAtBits_plan {m : ℕ} (n b : ℕ) (G : ZMat m m) :
    (certifiedPlanAtBits n b G).plan = (runWithFuel n b G).1.map (fun A => A.val.plan) := rfl

/-- Run Bareiss elimination and the certificate check on `G` at bit width `gramBits G`. -/
@[expose] def certifiedPlan {m : ℕ} (n : ℕ) (G : ZMat m m) : Result m :=
  certifiedPlanAtBits n (gramBits G) G

theorem certifiedPlan_eq {m : ℕ} (n : ℕ) (G : ZMat m m) :
    certifiedPlan n G = certifiedPlanAtBits n (gramBits G) G := rfl

private theorem mapped_backing {m n b : ℕ} {G : ZMat m m} {P : Plan m}
    (z : Option {A : BareissRun m b // A.plan.Certified n G})
    (h : z.map (fun A => A.val.plan) = some P) :
    ∃ A : BareissRun m b, A.plan=P ∧ A.plan.Certified n G := by
  cases z with
  | none => cases h
  | some A =>
    have e : A.val.plan = P := Option.some.inj h
    exact ⟨A.val,e,A.property⟩

theorem certifiedPlan_backing {m n : ℕ} {G : ZMat m m} {P : Plan m}
    (h : (certifiedPlan n G).plan = some P) :
    ∃ A : BareissRun m (coeffBits m n (gramBits G)), A.plan = P ∧ A.plan.Certified n G := by
  rw [certifiedPlan_eq,certifiedPlanAtBits_plan] at h
  exact mapped_backing (m:=m) (n:=n) (b:=coeffBits m n (gramBits G)) (G:=G) (P:=P)
    (runWithFuel n (gramBits G) G).1 h

theorem certifiedPlan_sound {m n : ℕ} {G : ZMat m m} {P : Plan m}
    (h : (certifiedPlan n G).plan = some P) : P.Certified n G := by
  obtain ⟨A,rfl,hA⟩ := certifiedPlan_backing h
  exact hA

theorem certifiedPlan_width {m n : ℕ} {G : ZMat m m} {P : Plan m}
    (h : (certifiedPlan n G).plan = some P) :
    P.den.natAbs ≤ 2^(coeffBits m n (gramBits G)) ∧
    ∀ i a, (P.coeff i a).natAbs ≤ 2^(coeffBits m n (gramBits G)) := by
  obtain ⟨A,rfl,_⟩ := certifiedPlan_backing h
  exact A.width

theorem certifiedPlan_time {m : ℕ} (n : ℕ) (G : ZMat m m) :
    (certifiedPlan n G).bitTime ≤ timePoly m n (gramBits G) :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

theorem certifiedPlan_space {m : ℕ} (n : ℕ) (G : ZMat m m) :
    (certifiedPlan n G).storage ≤ spacePoly m n (gramBits G) :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.sub_le _ _) _)) _

end HadamardCount.Listing.Elimination
