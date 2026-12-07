/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Proof.LeafCheck
import HadamardCount.Listing.Machine.Proof.LeafCopy
import HadamardCount.Listing.Machine.Input

/-!
# The first inexact quotient at a pivot leaf

The reconstruction visits entries in row order. At the first inexact quotient, it computes
the quotient in `leafX` and returns before storing it in the reconstructed matrix.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions Code.Reg Code.Leaf
open scoped Function

/-- For a nonzero denominator, the machine computes the quotient in `leafX`. A failed
exact-division test jumps to the return before the store to the reconstructed matrix. -/
theorem listing_rejects_inexact : ListingRejectsInexact := by
  intro I c hpc δ u hd hbad
  let a := { c.write leafX (u / δ) with pc := Code.Leaf.divideNumerator leafAt + 1 }
  let b := { a.write leafY (δ * (u / δ)) with pc := Code.Leaf.divideNumerator leafAt + 2 }
  let d := { b with pc := Code.Leaf.returnToSearch leafAt }
  have h₁ : step listingProgram I c = some a := by
    unfold step
    rw [hpc, leaf_placed.fetch (i := 17) rfl]
    simp [Instruction.exec, Operand.val, ArithOp.apply, δ, u, hd, a, hpc]
  have h₂ : step listingProgram I a = some b := by
    unfold step
    dsimp only [a]
    rw [leaf_placed.fetch (i := 18) rfl]
    simp [Instruction.exec, Operand.val, ArithOp.apply, δ, b, a, Config.write,
      leafX, denominator]
  have h₃ : step listingProgram I b = some d := by
    unfold step
    dsimp only [b]
    rw [leaf_placed.fetch (i := 19) rfl]
    simp [Instruction.exec, Operand.val, Comparison.holds, d, b, a, Config.write,
      leafY, leafX, leafSum]
    exact hbad
  refine ⟨d, ⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, iterate_shift, Function.iterate_one,
      next_of_step h₁, iterate_shift, Function.iterate_one, next_of_step h₂, next_of_step h₃]
  · intro j hj
    have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl
    · simp [h₁]
    · simp [next_of_step h₁, h₂]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iterate_shift, Function.iterate_one,
        next_of_step h₁, next_of_step h₂, h₃]
      exact Option.some_ne_none _

namespace TraceLeaf

private abbrev LeafRun (I : ℕ → ℤ) (c d : Config) := ∃ k, ListingSteps I c k d

private theorem LeafRun.trans {I : ℕ → ℤ} {a b c : Config}
    (h : LeafRun I a b) (h' : LeafRun I b c) : LeafRun I a c := by
  obtain ⟨k, hk, hd⟩ := h
  obtain ⟨l, hl, hd'⟩ := h'
  refine ⟨k + l, by rw [iterate_shift, hk, hl], ?_⟩
  intro j hj
  by_cases hj' : j < k
  · exact hd j hj'
  · obtain ⟨s, rfl⟩ : ∃ s, j = k + s := ⟨j - k, by omega⟩
    rw [iterate_shift, hk]
    exact hd' s (by omega)

private theorem LeafRun.single {I : ℕ → ℤ} {c d : Config}
    (h : step listingProgram I c = some d) : LeafRun I c d := by
  refine ⟨1, by simpa using next_of_step h, ?_⟩
  intro j hj
  have : j = 0 := by omega
  simp [this, h]

private theorem LeafRun.refl (I : ℕ → ℤ) (c : Config) : LeafRun I c c :=
  ⟨0, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem leafRun_of_runs {x : Instance} {V k : ℕ} {s : Finset ℕ} {c d : Config}
    (h : Runs listingProgram x.input V s c k d) : LeafRun x.input c d :=
  ⟨k, h.iterate, h.defined⟩

private theorem start_reconstruct (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (i : Fin x.t) (j : Fin x.n) (c : Config) (hpc : c.pc = leafAt)
    (hstate : NumState x P Q c) (hbase : c.mem candidateBase = candidateStart x.t x.n) :
    ∃ d, LeafRun x.input c d ∧ d.pc = reconstructRow leafAt ∧
      ReconstructRowInv x P Q c 0 d := by
  let a := {c.write leafRow 0 with pc := leafAt + 1}
  let b := {a with pc := leafAt + 2}
  let d := {b with pc := reconstructRow leafAt}
  have hs₁ : step listingProgram x.input c = some a := by
    unfold step
    have hf0 : listingProgram[leafAt]? = some (.assign leafRow (.const 0)) :=
      Nat.add_zero leafAt ▸ leaf_placed.fetch (i := 0) rfl
    rw [hpc, hf0]
    simp [Instruction.exec, Operand.val, a, hpc]
  have ht : x.t ≠ 0 := by have := i.isLt; omega
  have hn : x.n ≠ 0 := by have := j.isLt; omega
  have hs₂ : step listingProgram x.input a = some b := by
    unfold step
    dsimp only [a]
    rw [leaf_placed.fetch (i := 1) rfl]
    simp [Instruction.exec, Comparison.holds, Operand.val, Instance.input,
      inputArray_height, ht, a, b]
  have hs₃ : step listingProgram x.input b = some d := by
    unfold step
    dsimp only [b]
    rw [leaf_placed.fetch (i := 2) rfl]
    simp [Instruction.exec, Comparison.holds, Operand.val, Instance.input,
      inputArray_width, hn, b, d]
  refine ⟨d, ((LeafRun.single hs₁).trans (LeafRun.single hs₂)).trans (LeafRun.single hs₃), rfl,
    hstate.congr ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro k hk
    have : k ≠ leafRow := by unfold leafRow; omega
    simp [d, b, a, Config.write, Function.update_of_ne this]
  · simpa [d, b, a, Config.write, candidateBase, leafRow] using hbase
  · simp [d, b, a, Config.write]
  · intro a b h
    simp at h

private theorem open_row (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (i : Fin x.t) (c₀ c : Config)
    (hpc : c.pc = reconstructRow leafAt) (h : ReconstructRowInv x P Q c₀ i.val c) :
    ∃ d, LeafRun x.input c d ∧ d.pc = reconstructEntry leafAt ∧
      ReconstructionInv x P Q c₀ i 0 d := by
  let d := {c.write leafColumn 0 with pc := reconstructEntry leafAt}
  have hs : step listingProgram x.input c = some d := by
    unfold step
    rw [hpc, leaf_placed.fetch (i := 3) rfl]
    simp [Instruction.exec, Operand.val, d, hpc]
  rcases h with ⟨hm, hb, hi, hpre, hc, hr⟩
  refine ⟨d, LeafRun.single hs, rfl, hm.congr ?_, ?_, ?_, ?_, ?_, hc, hr⟩
  · intro k hk
    have : k ≠ leafColumn := by unfold leafColumn; omega
    simp [d, Config.write, Function.update_of_ne this]
  · simpa [d, Config.write, candidateBase, leafColumn] using hb
  · simpa [d, Config.write, leafRow, leafColumn] using hi
  · simp [d, Config.write]
  · intro a b hb'
    have haddr : candidateStart x.t x.n + a.val * x.n + b.val ≠ leafColumn := by
      unfold candidateStart eliminationStart leafColumn
      omega
    simpa [d, Config.write, Function.update_of_ne haddr] using hpre a b (by simpa using hb')

/-- If the earlier quotients are exact and this quotient is inexact, reconstruction
reaches this entry with the earlier entries filled and branches to the return. -/
private theorem first_inexact (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (hP : x.elimination.plan = some P) (hQ : ∀ a j, (Q a j).natAbs ≤ x.E)
    (c : Config) (hpc : c.pc = leafAt) (hstate : NumState x P Q c)
    (hbase : c.mem candidateBase = candidateStart x.t x.n)
    (i : Fin x.t) (j : Fin x.n)
    (hearlier : ∀ (a : Fin x.t) (b : Fin x.n), a.val * x.n + b.val < i.val * x.n + j.val →
      ExactCell P Q a b) (hbad : ¬ ExactCell P Q i j) :
    ∃ d v e, LeafRun x.input c d ∧ d.pc = reconstructEntry leafAt ∧ d.mem leafRow = i.val ∧
      d.mem leafColumn = j.val ∧ CandidatePrefix (P.candidate Q) (i.val * x.n + j.val) d ∧
      LeafRun x.input d v ∧ v.pc = divideNumerator leafAt ∧
      v.mem leafRow = i.val ∧ v.mem leafColumn = j.val ∧
      v.mem leafSum = P.numerator Q i j ∧ v.mem denominator = P.den ∧
      ListingSteps x.input v 3 e ∧ e.pc = leafReturn ∧ PreservesRecord c e := by
  let V := 2 ^ Leaf.leafWordBits x.t x.n x.b x.bc - 1
  have haddr : writerAddressLimit x.t x.n ≤ V := by
    apply Nat.le_sub_one_of_lt
    apply writerAddressLimit_lt_pow
    dsimp [V, Leaf.leafWordBits]
    omega
  have hcert := Elimination.certifiedPlan_sound hP
  have hrt : P.r ≤ x.t := by simpa using Fintype.card_le_of_injective P.row hcert.2.2.1
  have hn : 0 < x.n := by have := j.isLt; omega
  obtain ⟨hfit, _, _⟩ := leafFit x P Q hP hQ
  have rows (m : ℕ) (hm : m ≤ i.val) :
      ∃ d, LeafRun x.input c d ∧ d.pc = reconstructRow leafAt ∧
        ReconstructRowInv x P Q c m d := by
    induction m with
    | zero => exact start_reconstruct x P Q i j c hpc hstate hbase
    | succ m ih =>
      obtain ⟨a, ha, hpa, hf⟩ := ih (by omega)
      let u : Fin x.t := ⟨m, by have := i.isLt; omega⟩
      have hu : u.val + 1 < x.t := by have := i.isLt; dsimp [u]; omega
      have hex (v : Fin x.n) : ExactCell P Q u v := by
        apply hearlier
        have hh := Nat.mul_le_mul_right x.n (show m + 1 ≤ i.val by omega)
        rw [Nat.add_mul, Nat.one_mul] at hh
        have := v.isLt
        dsimp [u]
        omega
      obtain ⟨_, d, hr, _, hres, _⟩ :=
        reconstructRowStep x P Q V haddr hrt hcert.2.1 hcert.1 hn hfit c u a hpa hf
      rcases hres with h | ⟨h, _⟩
      · exact ⟨d, ha.trans (leafRun_of_runs hr), by simpa only [hu, ↓reduceIte] using h.2.1, h.2.2⟩
      · exact (h hex).elim
  obtain ⟨a, ha, hpa, hfa⟩ := rows i.val le_rfl
  obtain ⟨b, hb, hpb, hfb⟩ := open_row x P Q i c a hpa hfa
  have columns (m : ℕ) (hm : m ≤ j.val) :
      ∃ d, LeafRun x.input b d ∧ d.pc = reconstructEntry leafAt ∧
        ReconstructionInv x P Q c i m d := by
    induction m with
    | zero => exact ⟨b, LeafRun.refl _ _, hpb, hfb⟩
    | succ m ih =>
      obtain ⟨d, hd, hpd, hfd⟩ := ih (by omega)
      let v : Fin x.n := ⟨m, by have := j.isLt; omega⟩
      have hv : v.val + 1 < x.n := by have := j.isLt; dsimp [v]; omega
      have hex : ExactCell P Q i v := hearlier i v (by dsimp [v]; omega)
      obtain ⟨_, e, hr, _, hres, _⟩ :=
        reconstructColumnStep x P Q V haddr hrt hcert.2.1 hcert.1 hfit i c v d hpd hfd
      rcases hres with h | ⟨h, _⟩
      · exact ⟨e, hd.trans (leafRun_of_runs hr), by simpa only [hv, ↓reduceIte] using h.2.1, h.2.2⟩
      · exact (h hex).elim
  obtain ⟨d, hd, hpd, hfd⟩ := columns j.val le_rfl
  obtain ⟨_, v, hv, _, hpv, hfv, hs⟩ :=
    numeratorForCell x P Q V haddr hrt hcert.2.1 hfit i c j d hpd hfd
  have hD := hfv.1.2.1
  obtain ⟨e, hve, hpe, hr, hc⟩ := listing_rejects_inexact x.input v hpv
    (by rw [hD]; exact ne_of_gt hcert.1)
    (by rw [hD, hs]; exact hbad)
  exact ⟨d, v, e, (ha.trans hb).trans hd, hpd, hfd.2.2.1, hfd.2.2.2.1, hfd.2.2.2.2.1,
    leafRun_of_runs hv, hpv, hfv.2.2.1, hfv.2.2.2.1, hs, hD, hve, hpe,
    hc.trans hfv.2.2.2.2.2.1, hr.trans hfv.2.2.2.2.2.2⟩

/-- If a pivot leaf has an inexact quotient, reconstruction reaches the first such entry in row
order. The earlier entries hold their quotients when reconstruction reaches that entry. -/
theorem first_leaf_rejection (x : Instance) (P : Plan x.t) (p : List ℕ) (c : Config)
    (hpc : c.pc = Code.Search.visitLeaf (Route.pivot P).bodyAt)
    (hf : SearchState (.pivot P) p c) (hp : p.length = P.r) :
    ListingFirstInexactAt x.input P (compositionMatrix (Route.pivot P).E P.r x.n p) c := by
  let r : Route x := .pivot P
  let Q := compositionMatrix r.E P.r x.n p
  intro i j hearlier hbad
  have hP : x.elimination.plan = some P := hf.1.1.2.2.1
  obtain ⟨hQ,k₁,c₁,hR₁,_,hpc₁,hf₁,hn,hrec₁⟩ := preparePivotLeaf x P p c hpc hf hp
  have he := hf₁.1.1.2.1
  have hb : c₁.mem candidateBase = candidateStart x.t x.n := he.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d, v, e, hcd, hpd, hi, hj, hprefix, hdv, hpv, hiv, hjv, hs, hD, hve, hpe, hrec⟩ :=
    first_inexact x P Q hP hQ c₁ hpc₁ hn hb i j hearlier hbad
  obtain ⟨k, hk⟩ := (leafRun_of_runs hR₁).trans hcd
  obtain ⟨l, hl⟩ := hdv
  exact ⟨d, v, e, k, l, hk, hpd, hi, hj, hprefix, hl, hpv, hiv, hjv, hs, hD, hve, hpe,
    hrec.2.trans hrec₁.2, hrec.1.trans hrec₁.1⟩

end TraceLeaf

end HadamardCount.Listing.Machine
