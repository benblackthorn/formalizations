/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationPropose

/-!
# The certificate check

`certify` checks a pivot plan against `G`: the denominator is positive, there are at most
`n` pivot rows, the pivot rows are distinct, and `den * G i j = ∑ a, coeff i a * G (row a) j`
for all `i` and `j`, each sum computed in words of `b` bits. A failed check ends the run; a
passing run returns a proof that the plan is certified (`Plan.Certified`).
`proposeAndCertify` runs Bareiss elimination and then this check.
-/

public section


namespace HadamardCount.Listing.Elimination

/-- `b`-bit word paired with a proof that its integer value equals `z`. -/
abbrev TrackedWord (b : ℕ) (z : ℤ) := {w : Word b // w.val = z}

/-- Evaluate `f ()` for `c + 2` units of fuel as a `TrackedWord`, failing if `|f ()| > 2^b`. -/
@[expose] def tracked (b c : ℕ) (f : Unit → ℤ) : FuelM (TrackedWord b (f ())) :=
  instr (c+2) (fun _ =>
    let z := f ()
    if h : z.natAbs ≤ 2^b then some ⟨⟨z,h⟩,rfl⟩ else none)

/-- Add two tracked words in `FuelM`, failing if the sum overflows `b` bits. -/
@[expose] def addV {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    FuelM (TrackedWord b (x+y)) := do
  let z ← tracked b 1 (fun _ => u.1.1+v.1.1)
  pure ⟨z.1,by rw [z.2,u.2,v.2]⟩

/-- Multiply two tracked words in `FuelM`, failing if the product overflows `b` bits. -/
@[expose] def mulV {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    FuelM (TrackedWord b (x*y)) := do
  let z ← tracked b 1 (fun _ => u.1.1*v.1.1)
  pure ⟨z.1,by rw [z.2,u.2,v.2]⟩

/-- A test of `P i` for every `i < k`, as a loop that charges `k + 4` units before each test
with `k` tests left after it, enough to renumber the index. It stops at the first failure. -/
@[expose] def checkAll : (k : ℕ) → (P : Fin k → Prop) →
    ((i : Fin k) → FuelM (PLift (P i))) → FuelM (PLift (∀ i, P i))
  | 0, _, _ => pure ⟨fun i => Fin.elim0 i⟩
  | k+1, P, f => do
    let _ ← instr (k+4) (fun _ => some ())
    let h ← f 0
    let t ← checkAll k (fun i => P i.succ) (fun i => f i.succ)
    pure ⟨Fin.cases h.down t.down⟩

/-- Sum `k` tracked words in `FuelM`, checking word bounds at each addition. -/
@[expose] def dotSum {b : ℕ} : (k : ℕ) → (f : Fin k → ℤ) →
    ((i : Fin k) → FuelM (TrackedWord b (f i))) → FuelM (TrackedWord b (∑ i, f i))
  | 0, _, _ => pure ⟨Word.zero b,by simp [Word.zero]⟩
  | k+1, f, get => do
    let _ ← instr (k+4) (fun _ => some ())
    let a ← get 0
    let r ← dotSum k (fun i => f i.succ) (fun i => get i.succ)
    let s ← addV a r
    pure ⟨s.1,by rw [s.2,Fin.sum_univ_succ]⟩

/-- Compare two tracked words in `FuelM` and return a proof of equality when they match. -/
@[expose] def checkEqual {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    FuelM (PLift (x=y)) := do
  let h ← checkP (u.1.1=v.1.1)
  pure ⟨u.2.symm.trans (h.down.trans v.2)⟩

/-- Check in `FuelM` that `A.plan` satisfies `Plan.Certified n G`, returning a proof if every
check passes. -/
@[expose] def certify {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    FuelM (PLift (A.plan.Certified n G)) := do
  let hd ← checkP (0<A.plan.den)
  let hr ← checkP (A.plan.r≤n)
  let hi ← checkAll A.plan.r _ (fun i => checkAll A.plan.r _ (fun j =>
     instr 7 (fun _ => if h : A.plan.row i = A.plan.row j →
       i=j then some (PLift.up h) else none)))
  let he ← checkAll m _ (fun i => checkAll m _ (fun j => do
    let den ← instr 1 (fun _ => some (⟨A.den,rfl⟩ : TrackedWord b A.plan.den))
    let gij ← tracked b 3 (fun _ => G i j)
    let left ← mulV den gij
    let right ← dotSum A.plan.r (fun a => A.plan.coeff i a * G (A.plan.row a) j)
      (fun a => do
        let c ← instr 5 (fun _ => some (⟨A.coeff[finProdFinEquiv (i,a)],rfl⟩ :
          TrackedWord b (A.plan.coeff i a)))
        let g ← tracked b 4 (fun _ => G (A.plan.row a) j)
        mulV c g)
    checkEqual left right))
  pure ⟨hd.down,hr.down,(fun {i j} h => hi.down i j h),he.down⟩

/-- Run Bareiss elimination and then the certificate check. A passing run returns the result
of elimination with a proof that its pivot plan is certified. -/
@[expose] def proposeAndCertify {m : ℕ} (b n : ℕ) (G : ZMat m m) :
    FuelM {A : BareissRun m b // A.plan.Certified n G} := do
  let A ← propose b n G
  let h ← certify n G A
  pure ⟨A,h.down⟩

end HadamardCount.Listing.Elimination
