/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Proof.Output
import HadamardCount.Listing.Machine.Proof.LeafCopy
import HadamardCount.Listing.Machine.Input
import HadamardCount.Listing.Machine.Tactic

/-!
# The pivot leaf check

After copying the pivot rows and reconstructing the candidate entries, the leaf check
verifies the pivot rows, the Gram matrix and the entry bounds.
-/

public section

namespace HadamardCount.Listing.Machine

open Code Instructions Code.Reg Code.Leaf
open scoped BigOperators

local notation "LeafRegs" => Finset.Ico 104 128

private def gramTermCells : Finset ℕ := Finset.Ico 106 111 ∪ {114}

local macro "leaf_fit" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (first | omega |
    (simp (disch := omega) only [inRange_cons, inRange_nil, Operand.ints_memory,
      Operand.ints_const, Operand.ints_input, Address.ints_one, Address.ints_two, Address.ints,
      Option.elim, Function.update_self, Function.update_of_ne, List.cons_append, List.nil_append,
      List.singleton_append, and_true, true_and,
      Operand.val_memory, Operand.val_const, Operand.val_input, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_singleton, gramTermCells,
      leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY, leafRowOffset,
      leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
      entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
      pivotMatrixBase, Phase.cells, Phase.registerBounds, Int.natCast_mul, Int.natCast_add,
      Nat.cast_ofNat, zero_add, leafReturn, leafAt_eq, $ts,*] <;>
      (first
        | omega
        | (apply Or.inl; omega)
        | (apply Or.inr; omega)
        | (repeat' apply And.intro
           all_goals first | omega |
             exact le_trans (b := (1024 : ℤ))
               (by simp only [leafReturn, leafAt_eq]; decide) (by omega))))))
local macro "leaf_norm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm [leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY,
    leafRowOffset, leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
    entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
    pivotMatrixBase, Int.natCast_mul, Int.natCast_add, Nat.cast_ofNat, Int.natCast_succ,
    zero_add, $ts,*])

local macro "leaf_cond" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| cond [leafRow, leafColumn, leafSum, leafPivot, leafOffset, leafX, leafY,
    leafRowOffset, leafOtherOffset, leafGramOffset, leafCoordinate, leafCells, leafNegBound,
    entryLimit, denominator, rank, candidateBase, coefficientsBase, pivotRowsBase,
    pivotMatrixBase, Int.natCast_mul, Int.natCast_add, Nat.cast_ofNat, $ts,*])

local macro "leaf_assign" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
      refine Wp.assign
        (by dsimp only [startPivotTest, testPivotRow, startGramTest, testGramRow, testGramEntry,
              startEntryTest]
            repeat rw [Nat.add_assoc leafAt]
            apply leaf_placed.fetch; rfl)
        (by leaf_fit [$ts,*]) (by leaf_fit []) ?_ <;> leaf_norm [$ts,*]))
local macro "leaf_compute" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
      refine Wp.compute
        (by dsimp only [testPivotRow, testPivotEntry, testGramRow, testGramEntry, gramTerm,
              compareGramEntry, startEntryTest, testBound]
            repeat rw [Nat.add_assoc leafAt]
            apply leaf_placed.fetch; rfl)
        rfl (by leaf_fit [$ts,*]) (by leaf_fit []) ?_ <;> leaf_norm [$ts,*]))
local macro "leaf_yes" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| refine Wp.jumpIf_pos
      (by dsimp only [startPivotTest, testPivotEntry, startGramTest, testGramEntry, gramTerm,
            compareGramEntry, startEntryTest, testTernary, testBound]
          repeat rw [Nat.add_assoc leafAt]
          apply leaf_placed.fetch; rfl)
      (by leaf_cond [$ts,*]) (by leaf_fit [$ts,*]) ?_)
local macro "leaf_no" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| refine Wp.jumpIf_neg
      (by dsimp only [startPivotTest, testPivotEntry, startGramTest, testGramEntry, gramTerm,
            compareGramEntry, startEntryTest, testTernary, testBound]
          repeat rw [Nat.add_assoc leafAt]
          apply leaf_placed.fetch; rfl)
      (by leaf_cond [$ts,*]) (by leaf_fit [$ts,*]) ?_)


private theorem letterGuard (x : Instance) (V : ℕ) (hV : 1024 ≤ V)
    (c : Config) (z : ℤ) (hz : z.natAbs ≤ V)
    (hpc : c.pc = leafAt+71) (hval : c.mem leafX = z) :
    Wp listingProgram x.input V LeafRegs c fun k c' => k ≤ 5 ∧
      c'.pc = (if x.D.Allows z then testBound leafAt else leafReturn) ∧
      c'.mem = c.mem ∧ c'.current = c.current ∧ c'.records = c.records := by
  classical
  obtain ⟨_,_,ht, hb, hr, _⟩ := leafLabels
  have hret : Code.Leaf.returnToSearch leafAt ≤ 1024 := hr
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hval
    subst pc
    cases hD : x.D with
    | integers =>
      have h2 : x.input 2 = 2 := by rw [show x.input 2 = x.D.position from rfl, hD]; rfl
      leaf_yes [h2]
      exact Wp.done ⟨by decide, by simp [Alphabet.Allows], rfl,rfl,rfl⟩
    | sign =>
      have h2 : x.input 2 = 0 := by rw [show x.input 2 = x.D.position from rfl, hD]; rfl
      leaf_no [h2]
      leaf_no [h2]
      by_cases hpos : z = 1
      · leaf_yes [hval,hpos]
        exact Wp.done ⟨by decide, by simp [Alphabet.Allows,hpos],rfl,rfl,rfl⟩
      · leaf_no [hval]
        by_cases hneg : z = -1
        · leaf_yes [hval,hneg]
          exact Wp.done ⟨by decide, by simp [Alphabet.Allows,hneg],rfl,rfl,rfl⟩
        · leaf_no [hval]
          refine Wp.jump (leaf_placed.fetch (i := 75) rfl)
            (by simp only [returnToSearch, leafAt_eq]; omega) ?_
          exact Wp.done ⟨by decide, by simp [Alphabet.Allows,hpos,hneg],rfl,rfl,rfl⟩
    | ternary =>
      have h2 : x.input 2 = 1 := by rw [show x.input 2 = x.D.position from rfl, hD]; rfl
      leaf_no [h2]
      leaf_yes [h2]
      by_cases hlow : z < -1
      · leaf_yes [hval]
        have hn : ¬ Alphabet.ternary.Allows z := by simp only [Alphabet.Allows]; omega
        exact Wp.done ⟨by decide, by change leafReturn = _; rw [ite_eq_right hn],rfl,rfl,rfl⟩
      · leaf_no [hval]
        by_cases hhigh : 1 < z
        · leaf_yes [hval]
          have hn : ¬ Alphabet.ternary.Allows z := by simp only [Alphabet.Allows]; omega
          exact Wp.done ⟨by decide, by change leafReturn = _; rw [ite_eq_right hn],rfl,rfl,rfl⟩
        · leaf_no [hval]
          have hy : Alphabet.ternary.Allows z := by simp only [Alphabet.Allows]; omega
          exact Wp.done ⟨by decide, by change testBound leafAt = _; rw [ite_eq_left hy],rfl,rfl,rfl⟩

private def EntryInv (x : Instance) (g : Fin (x.t*x.n) → ℤ) (c₀ : Config)
    (i : ℕ) (c : Config) : Prop :=
  c.mem leafOffset = i ∧ c.mem leafCells = x.t*x.n ∧
  c.mem candidateBase = candidateStart x.t x.n ∧
  c.mem entryLimit = x.E ∧ c.mem leafNegBound = -(x.E : ℤ) ∧
  (∀ a : Fin (x.t*x.n), c.mem (candidateStart x.t x.n+a.val) = g a) ∧
  c.current = c₀.current ∧ c.records = c₀.records

private theorem entryStep (x : Instance) (g : Fin (x.t*x.n) → ℤ) (V : ℕ)
    (haddr : writerAddressLimit x.t x.n ≤ V) (hE : x.E ≤ V)
    (hg : ∀ a, (g a).natAbs ≤ V) (c₀ : Config) (i : Fin (x.t*x.n))
    (c : Config) (hpc : c.pc = testEntry leafAt) (h : EntryInv x g c₀ i.val c) :
    Wp listingProgram x.input V LeafRegs c fun k c' => k ≤ 10 ∧
      CheckExit (EntryOK x (g i))
        (if i.val+1 < x.t*x.n then testEntry leafAt else startOutput leafAt)
        leafReturn (EntryInv x g c₀ (i.val+1)) c' ∧
        c'.current = c₀.current ∧ c'.records = c₀.records := by
  classical
  obtain ⟨hV,hcap,_,_,_,hlenV⟩ := leafAddresses haddr
  obtain ⟨_,hloop,_,_,hr,_⟩ := leafLabels
  rcases h with ⟨hi,hlen,hbase,hbound,hneg,hdata,hcur,hrec⟩
  have hz := hg i
  have hcell := hdata i
  have hil := i.isLt
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hi hlen hbase hbound hneg hdata hcur hrec hcell
    subst pc
    refine Wp.load (a := candidateStart x.t x.n+i.val) (leaf_placed.fetch (i := 70) rfl)
      (by leaf_norm [hbase,hi]) (by leaf_fit [hbase,hi,hcell])
      (by leaf_fit []) ?_
    leaf_norm [hcell]
    refine Wp.bind (letterGuard x V hV _ (g i) hz rfl rfl) ?_
    rintro k c' ⟨hk,hpc',hm,hcur',hrec'⟩
    have hi' : c'.mem leafOffset = i.val := by rw [hm]; leaf_norm [hi]
    have hlen' : c'.mem leafCells = x.t*x.n := by rw [hm]; leaf_norm [hlen]
    have hb' : c'.mem candidateBase = candidateStart x.t x.n := by rw [hm]; leaf_norm [hbase]
    have hbound' : c'.mem entryLimit = x.E := by rw [hm]; leaf_norm [hbound]
    have hneg' : c'.mem leafNegBound = -(x.E : ℤ) := by rw [hm]; leaf_norm [hneg]
    have hz' : c'.mem leafX = g i := by rw [hm]; leaf_norm []
    have hdata' (a : Fin (x.t*x.n)) : c'.mem (candidateStart x.t x.n+a.val) = g a := by
      have ha : 132 ≤ candidateStart x.t x.n+a.val := by
        unfold candidateStart eliminationStart; omega
      rw [hm]
      leaf_norm [hdata]
    by_cases hD : x.D.Allows (g i)
    · rw [ite_eq_left hD] at hpc'
      cases c' with
      | mk pc' mem' written' records' current' =>
        dsimp only at hpc' hi' hlen' hb' hbound' hneg' hz' hcur' hrec' hdata'
        subst pc' records' current'
        by_cases hupper : g i ≤ (x.E : ℤ)
        swap
        · leaf_yes [hz',hbound']
          exact Wp.done ⟨by omega, Or.inr ⟨fun h => hupper h.2.2,rfl⟩,hcur,hrec⟩
        leaf_no [hz',hbound']
        by_cases hlower : -(x.E : ℤ) ≤ g i
        swap
        · leaf_yes [hz',hneg']
          exact Wp.done ⟨by omega, Or.inr ⟨fun h => hlower h.2.1,rfl⟩,hcur,hrec⟩
        leaf_no [hz',hneg']
        leaf_compute [hi']
        refine Wp.jumpIf (leaf_placed.fetch (i := 81) rfl) (by leaf_fit [hlen']) ?_
        apply Wp.done
        refine ⟨by omega, Or.inl ⟨⟨hD,hlower,hupper⟩, ?_, ?_⟩, hcur, hrec⟩
        · leaf_norm [hlen', Comparison.holds]
          have e : (↑i.val + 1 < (x.t : ℤ)*x.n) ↔ i.val+1 < x.t*x.n := by exact_mod_cast Iff.rfl
          simp only [decide_eq_true_eq,e]
        · refine ⟨by leaf_norm [],by leaf_norm [hlen'],by leaf_norm [hb'],
            by leaf_norm [hbound'],by leaf_norm [hneg'],?_,hcur,hrec⟩
          intro a
          have ha : 132 ≤ candidateStart x.t x.n+a.val := by
            unfold candidateStart eliminationStart; omega
          leaf_norm [hdata']
    · exact Wp.done ⟨by omega, Or.inr ⟨fun h => hD h.1, by simpa [hD] using hpc'⟩,
        hcur'.trans hcur, hrec'.trans hrec⟩

private theorem checkEntries (x : Instance) (g : Fin (x.t*x.n) → ℤ) (V : ℕ)
    (haddr : writerAddressLimit x.t x.n ≤ V) (hE : x.E ≤ V)
    (hg : ∀ a, (g a).natAbs ≤ V) (c : Config) (hpc : c.pc = startEntryTest leafAt)
    (hbase : c.mem candidateBase = candidateStart x.t x.n)
    (hbound : c.mem entryLimit = x.E)
    (hdata : ∀ a : Fin (x.t*x.n), c.mem (candidateStart x.t x.n+a.val) = g a) :
    Wp listingProgram x.input V LeafRegs c fun k c' => k ≤ 4+10*(x.t*x.n) ∧
      CheckExit (∀ a, EntryOK x (g a)) (startOutput leafAt) leafReturn
        (fun c' => c'.mem leafCells = x.t*x.n) c' ∧ c'.current = c.current ∧
      c'.records = c.records := by
  obtain ⟨hv,_,_,ht,hn,hlen⟩ := leafAddresses haddr
  obtain ⟨ho,_,_,_,_,_⟩ := leafLabels
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hbase hbound hdata
    subst pc
    leaf_assign []
    leaf_compute [Instance.input,inputArray_height,inputArray_width]
    by_cases hz : x.t*x.n = 0
    · have hz' : (x.t : ℤ)*x.n = 0 := by exact_mod_cast hz
      leaf_yes [hz']
      refine Wp.done ⟨by omega, Or.inl ⟨fun a => ?_,rfl,by leaf_norm []⟩,rfl,rfl⟩
      have := a.isLt
      omega
    · leaf_no []
      leaf_compute [hbound]
      let c₀ := Config.mk (startEntryTest leafAt) mem written records current
      refine Wp.mono (checkLoop (J := EntryInv x g c₀)
        (entryStep x g V haddr hE hg c₀) (x.t*x.n-1) 0 _ (by omega) rfl ?_) ?_
      · refine ⟨rfl, rfl, by leaf_norm [hbase], by leaf_norm [hbound],
          by leaf_norm [zero_sub], ?_, rfl, rfl⟩
        intro a
        have ha : 132 ≤ candidateStart x.t x.n+a.val := by
          unfold candidateStart eliminationStart; omega
        leaf_norm [hdata]
      · intro k c' h
        have hwork := h.1
        rcases h.2 with ⟨⟨hpass,hpc',hs⟩ | ⟨hfail,hpc'⟩,hout⟩
        · exact ⟨by omega, Or.inl ⟨fun a => hpass a (Nat.zero_le _),hpc',hs.2.1⟩,hout⟩
        · exact ⟨by omega, Or.inr ⟨fun e => hfail (fun a _ => e a),hpc'⟩,hout⟩

private def PivotTestData (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (c : Config) : Prop :=
  c.mem rank = P.r ∧ c.mem pivotRowsBase = eliminationStart x.n ∧
  c.mem pivotMatrixBase = pivotMatrixStart x.n ∧
  c.mem candidateBase = candidateStart x.t x.n ∧
  (∀ a : Fin P.r, c.mem (eliminationStart x.n+a.val) = (P.row a).val) ∧
  PivotArray Q c ∧ HoldsCandidate A c

private theorem PivotTestData.congr {x : Instance} {P : Plan x.t} {Q : ZMat P.r x.n}
    {A : ZMat x.t x.n} {c c' : Config} (h : PivotTestData x P Q A c)
    (hm : ∀ a, a < 104 ∨ 128 ≤ a → c'.mem a = c.mem a) : PivotTestData x P Q A c' := by
  rcases h with ⟨hr,hpb,hqb,hcb,hp,hQ,hA⟩
  refine ⟨(hm _ (by decide)).trans hr,(hm _ (by decide)).trans hpb,(hm _ (by decide)).trans hqb,
    (hm _ (by decide)).trans hcb, ?_,?_,?_⟩
  · intro a
    rw [hm _ (Or.inr (by unfold eliminationStart; omega))]
    exact hp a
  · intro a b
    rw [hm _ (Or.inr (by unfold pivotMatrixStart; change 128 ≤ 128 + _ + _ + _; omega))]
    exact hQ a b
  · intro a b
    rw [hm _ (Or.inr (by unfold candidateStart eliminationStart; omega))]
    exact hA a b

private def PivotColInv (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (a : Fin P.r) (j : ℕ) (c : Config) : Prop :=
  PivotTestData x P Q A c ∧ c.mem leafPivot = a.val ∧ c.mem leafColumn = j ∧
  c.mem leafRowOffset = (P.row a).val*x.n ∧ c.mem leafOtherOffset = a.val*x.n

private theorem pivotEntryStep (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hr : P.r ≤ x.t)
    (hQ : ∀ a b, (Q a b).natAbs ≤ V) (hA : ∀ a b, (A a b).natAbs ≤ V)
    (a : Fin P.r) (c₀ : Config) (j : Fin x.n) (c : Config)
    (hpc : c.pc = testPivotEntry leafAt)
    (hf : PivotColInv x P Q A a j.val c ∧ PreservesRecord c₀ c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 7 ∧
      CheckExit (A (P.row a) j = Q a j)
        (if j.val+1 < x.n then testPivotEntry leafAt else leafAt+41)
        leafReturn (fun c' => PivotColInv x P Q A a (j.val+1) c' ∧ PreservesRecord c₀ c') c' ∧
      PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,hcap,_,ht,hn,htn⟩ := leafAddresses haddr
  have h1 := rowIndex_lt (P.row a).isLt j.isLt
  have h2 := rowIndex_lt (a.isLt.trans_le hr) j.isLt
  have hqb' : pivotMatrixStart x.n ≤ candidateStart x.t x.n := by
    unfold pivotMatrixStart candidateStart eliminationStart
    change 128 + _ ≤ _
    rw [Nat.mul_assoc 4]
    omega
  have hqa : (pivotMatrixStart x.n : ℤ)+(x.t*x.n : ℕ) ≤ V := by omega
  have h1' : 132 ≤ candidateStart x.t x.n+(P.row a).val*x.n+j.val := by
    unfold candidateStart eliminationStart
    omega
  have h2' : 128 ≤ pivotMatrixStart x.n+a.val*x.n+j.val := by
    unfold pivotMatrixStart
    change 128 ≤ 128 + _ + _ + _
    omega
  have hz := hA (P.row a) j
  have hw := hQ a j
  rcases hf with ⟨⟨hData,hap,hj,hrow,hother⟩,hout⟩
  have hcb := hData.2.2.2.1
  have hqb := hData.2.2.1
  have hX := hData.2.2.2.2.2.2 (P.row a) j
  have hY := hData.2.2.2.2.2.1 a j
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hap hj hrow hother hcb hqb hX hY
    subst pc
    leaf_compute [hrow,hj]
    refine Wp.load (a := candidateStart x.t x.n+(P.row a).val*x.n+j.val)
      (leaf_placed.fetch (i := 35) rfl)
      (by leaf_norm [hcb]; ring) (by leaf_fit [hcb,hX]) (by leaf_fit []) ?_
    leaf_norm [hX]
    leaf_compute [hother,hj]
    refine Wp.load (a := pivotMatrixStart x.n+a.val*x.n+j.val) (leaf_placed.fetch (i := 37) rfl)
      (by leaf_norm [hqb]; ring) (by leaf_fit [hqb,hY]) (by leaf_fit []) ?_
    leaf_norm [hY]
    by_cases hEq : A (P.row a) j = Q a j
    swap
    · leaf_yes []
      exact Wp.done ⟨by decide,Or.inr ⟨hEq,rfl⟩,⟨hout.1,hout.2⟩⟩
    · leaf_no []
      leaf_compute [hj]
      refine Wp.jumpIf (leaf_placed.fetch (i := 40) rfl)
        (by leaf_fit [Instance.input,inputArray_width]) ?_
      apply Wp.done
      refine ⟨by decide, Or.inl ⟨hEq,?_,?_⟩,⟨hout.1,hout.2⟩⟩
      · leaf_norm [Comparison.holds,Instance.input,inputArray_width]
        have h : ((j.val : ℤ)+1 < x.n) ↔ j.val+1 < x.n := by exact_mod_cast Iff.rfl
        simp only [decide_eq_true_eq,h]
      · refine ⟨⟨hData.congr (fun b hb => by leaf_norm []),by leaf_norm [hap],
          by leaf_norm [],by leaf_norm [hrow],by leaf_norm [hother]⟩,⟨hout.1,hout.2⟩⟩

private def PivotRowInv (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (c₀ : Config) (a : ℕ) (c : Config) : Prop :=
  PivotTestData x P Q A c ∧ c.mem leafPivot = a ∧ PreservesRecord c₀ c

private theorem pivotRowStep (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hr : P.r ≤ x.t)
    (hn : 0 < x.n) (hQ : ∀ a b, (Q a b).natAbs ≤ V) (hA : ∀ a b, (A a b).natAbs ≤ V)
    (c₀ : Config) (a : Fin P.r) (c : Config)
    (hpc : c.pc = testPivotRow leafAt) (hf : PivotRowInv x P Q A c₀ a.val c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 6+7*x.n ∧ CheckExit (∀ j, A (P.row a) j = Q a j)
        (if a.val+1 < P.r then testPivotRow leafAt else startGramTest leafAt)
        leafReturn (PivotRowInv x P Q A c₀ (a.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,hcap,_,ht,hnV,htn⟩ := leafAddresses haddr
  rcases hf with ⟨hD,ha,hout⟩
  have hpb := hD.2.1
  have hX := hD.2.2.2.2.1 a
  have hil := a.isLt
  have hrow := (P.row a).isLt
  have ht1 := Nat.mul_le_mul_right x.n hrow
  have ht2 := Nat.mul_le_mul_right x.n (hil.trans_le hr)
  rw [Nat.succ_mul] at ht1 ht2
  have hpbV : (eliminationStart x.n : ℤ)+P.r ≤ V := by
    unfold eliminationStart at *
    unfold writerAddressLimit at haddr
    have hb : eliminationStart x.n+P.r ≤ V := by
      unfold eliminationStart
      rw [Nat.mul_assoc 4]
      omega
    exact_mod_cast hb
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc ha hpb hX
    subst pc
    refine Wp.load (a := eliminationStart x.n+a.val) (leaf_placed.fetch (i := 30) rfl)
      (by leaf_norm [hpb,ha]) (by leaf_fit [hpb,ha,hX]) (by leaf_fit []) ?_
    leaf_norm [hX]
    leaf_compute [Instance.input,inputArray_width]
    leaf_compute [ha,Instance.input,inputArray_width]
    leaf_assign []
    refine Wp.bind (checkLoop (J := fun j c =>
        PivotColInv x P Q A a j c ∧ PreservesRecord c₀ c)
      (pivotEntryStep x P Q A V haddr hr hQ hA a c₀) (x.n-1) 0 _
      (by omega) rfl ?_) ?_
    · exact ⟨⟨hD.congr (fun b hb => by leaf_norm []),by leaf_norm [ha],rfl,rfl,rfl⟩,
        ⟨hout.1,hout.2⟩⟩
    · intro k c' h
      rcases h with ⟨hk, ⟨hpass,hpc',hstate,hout'⟩ | ⟨hfail,hpc'⟩,hrec⟩
      · rcases hstate with ⟨hD',ha',_,_,_⟩
        have hR := hD'.1
        cases c' with
        | mk pc' mem' written' records' current' =>
          dsimp only at hpc' ha' hR
          subst pc'
          leaf_compute [ha']
          refine Wp.jumpIf (leaf_placed.fetch (i := 42) rfl) (by leaf_fit [hR]) ?_
          apply Wp.done
          refine ⟨by rw [Nat.sub_add_cancel (by omega : 1 ≤ x.n)] at hk; omega,
            Or.inl ⟨fun j => hpass j (Nat.zero_le _),?_,?_⟩,hrec⟩
          · leaf_norm [hR,Comparison.holds]
            have e : ((a.val : ℤ)+1 < P.r) ↔ a.val+1 < P.r := by exact_mod_cast Iff.rfl
            simp only [decide_eq_true_eq,e]
          · exact ⟨hD'.congr (fun b hb => by leaf_norm []), by leaf_norm [], hrec⟩
      · exact Wp.done ⟨by rw [Nat.sub_add_cancel (by omega : 1 ≤ x.n)] at hk; omega,
          Or.inr ⟨fun e => hfail (fun j _ => e j),hpc'⟩,hrec⟩

private theorem checkPivotRows (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (A : ZMat x.t x.n) (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hr : P.r ≤ x.t)
    (hQ : ∀ a b, (Q a b).natAbs ≤ V) (hA : ∀ a b, (A a b).natAbs ≤ V)
    (c : Config) (hpc : c.pc = startPivotTest leafAt) (hD : PivotTestData x P Q A c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 3+P.r*(6+7*x.n) ∧ CheckExit (∀ a j, A (P.row a) j = Q a j)
        (startGramTest leafAt) leafReturn (fun _ => True) c' ∧ PreservesRecord c c' := by
  obtain ⟨hv,hcap,_,ht,hnV,htn⟩ := leafAddresses haddr
  have hR := hD.1
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hR
    subst pc
    let c₀ := Config.mk (startPivotTest leafAt) mem written records current
    leaf_assign []
    by_cases hz : P.r = 0
    · leaf_yes [hR,hz]
      refine Wp.done ⟨by omega,Or.inl ⟨fun a => ?_,rfl,trivial⟩,rfl,rfl⟩
      exfalso
      have hh := a.isLt
      omega
    · leaf_no [hR]
      by_cases hn : x.n = 0
      · leaf_yes [Instance.input,inputArray_width,hn]
        refine Wp.done ⟨by omega,Or.inl ⟨fun a j => ?_,rfl,trivial⟩,rfl,rfl⟩
        exfalso
        have hh := j.isLt
        omega
      · have hn' : (x.n : ℤ) ≠ 0 := by exact_mod_cast hn
        refine Wp.jumpIf_neg (leaf_placed.fetch (i := 29) rfl) ?_ ?_ ?_
        · simpa [Comparison.holds] using hn'
        · leaf_fit [Instance.input,inputArray_width]
        refine Wp.mono (checkLoop (J := PivotRowInv x P Q A c₀)
          (pivotRowStep x P Q A V haddr hr (by omega) hQ hA c₀)
          (P.r-1) 0 _ (by omega) rfl
          ⟨hD.congr (fun b hb => by leaf_norm []),rfl,rfl,rfl⟩) ?_
        intro k c' h
        have hk := h.1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ P.r)] at hk
        rcases h.2 with ⟨⟨hpass,hpc',_⟩ | ⟨hfail,hpc'⟩,hrec⟩
        · exact ⟨by omega,Or.inl ⟨fun a => hpass a (Nat.zero_le _),hpc',trivial⟩,hrec⟩
        · exact ⟨by omega,Or.inr ⟨fun e => hfail (fun a _ => e a),hpc'⟩,hrec⟩

private def GramData (x : Instance) (A : ZMat x.t x.n) (c : Config) : Prop :=
  c.mem candidateBase = candidateStart x.t x.n ∧ HoldsCandidate A c

private theorem GramData.congr {x : Instance} {A : ZMat x.t x.n} {c c' : Config}
    (h : GramData x A c) (hm : ∀ a, a < 104 ∨ 128 ≤ a → c'.mem a = c.mem a) :
    GramData x A c' :=
  ⟨(hm _ (by decide)).trans h.1, fun i j => (hm _ (.inr (by
    unfold candidateStart eliminationStart
    omega))).trans (h.2 i j)⟩

private theorem gramTerms (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (i j : Fin x.t)
    (hA : ∀ i k, (A i k).natAbs ≤ V)
    (hprod : ∀ a, (A i a * A j a).natAbs ≤ V)
    (hsum : ∀ k, (prefixSum (fun a => A i a*A j a) k).natAbs ≤ V) :
    ∀ (m a : ℕ) (c : Config), a+m+1 = x.n → c.pc = gramTerm leafAt →
    GramData x A c → c.mem leafRowOffset = i.val*x.n → c.mem leafOtherOffset = j.val*x.n →
    c.mem leafCoordinate = a → c.mem leafSum = prefixSum (fun a => A i a*A j a) a →
    Wp listingProgram x.input V gramTermCells c fun k c' =>
      k = 8*(m+1) ∧ c'.pc = compareGramEntry leafAt ∧
      c'.mem leafSum = rowGram A i j ∧ PreservesRecord c c' := by
  obtain ⟨hV,hcap,_,ht,hn,htn⟩ := leafAddresses haddr
  intro m a c ha hpc hM hi hj hp hs
  let Inv (a : ℕ) (c : Config) : Prop :=
    GramData x A c ∧ c.mem leafRowOffset = i.val*x.n ∧ c.mem leafOtherOffset = j.val*x.n ∧
      c.mem leafCoordinate = a ∧ c.mem leafSum = prefixSum (fun a => A i a * A j a) a
  have one : ∀ (aa : Fin x.n) c, c.pc = gramTerm leafAt → Inv aa.val c →
      Wp listingProgram x.input V gramTermCells c fun k d =>
        k = 8 ∧ d.pc = (if aa.val + 1 < x.n then gramTerm leafAt else compareGramEntry leafAt) ∧
          Inv (aa.val + 1) d ∧ PreservesRecord c d := by
    intro aa c hpc hI
    obtain ⟨hM, hi, hj, hp, hs⟩ := hI
    let a := aa.val
    have ha : a = aa.val := rfl
    have hlt := aa.isLt
    change c.mem leafSum = prefixSum (fun a => A i a * A j a) a at hs
    change c.mem leafCoordinate = a at hp
    have hmC : (i.val : ℤ)*x.n+a ≤ (x.t : ℤ)*x.n := by
      exact_mod_cast (rowIndex_lt i.isLt aa.isLt).le
    have hmQ : (j.val : ℤ)*x.n+a ≤ (x.t : ℤ)*x.n := by
      exact_mod_cast (rowIndex_lt j.isLt aa.isLt).le
    have hcn : 132 ≤ candidateStart x.t x.n+i.val*x.n+a := by
      unfold candidateStart eliminationStart; omega
    have hqn : 132 ≤ candidateStart x.t x.n+j.val*x.n+a := by
      unfold candidateStart eliminationStart; omega
    have hix := hA i aa
    have hjx := hA j aa
    have hprod1 := hprod aa
    have hsum0 := hsum a
    have hsum1 := hsum (a+1)
    have hsumE := prefixSum_succ (fun a => A i a*A j a) aa
    have hi0 : 0 ≤ (i.val : ℤ)*x.n := by positivity
    have hj0 : 0 ≤ (j.val : ℤ)*x.n := by positivity
    change prefixSum _ (a+1) = prefixSum _ a + _ at hsumE
    rw [hsumE] at hsum1
    have hC := hM.2 i aa
    have hQ := hM.2 j aa
    change c.mem (candidateStart x.t x.n + i.val*x.n+a) = A i aa at hC
    change c.mem (candidateStart x.t x.n + j.val*x.n+a) = A j aa at hQ
    have hCb := hM.1
    cases c with
    | mk pc mem written records current =>
      dsimp only at hpc hC hQ hCb hi hj hp hs
      subst pc
      leaf_compute [hi,hp]
      refine Wp.load (a := candidateStart x.t x.n+i.val*x.n+a) (leaf_placed.fetch (i := 53) rfl)
        (by leaf_norm [hCb]; ring) (by leaf_fit [hCb,hC]) (by leaf_fit []) ?_
      leaf_norm [hC]
      leaf_compute [hj,hp]
      refine Wp.load (a := candidateStart x.t x.n+j.val*x.n+a) (leaf_placed.fetch (i := 55) rfl)
        (by leaf_norm [hCb]; ring) (by leaf_fit [hCb,hQ]) (by leaf_fit []) ?_
      leaf_norm [hQ]
      leaf_compute []
      leaf_compute [hs]
      refine Wp.compute (v := (a : ℤ)+1) (leaf_placed.fetch (i := 58) rfl)
        (by leaf_norm [hp]; rfl)
        (by leaf_fit [hp]) (by simp [gramTermCells]) ?_
      leaf_norm [hp]
      have hInv : ∀ d : Config,
          (∀ b, b < 104 ∨ 128 ≤ b → d.mem b = mem b) →
          d.mem leafRowOffset = i.val*x.n → d.mem leafOtherOffset = j.val*x.n →
          d.mem leafCoordinate = a + 1 →
          d.mem leafSum = prefixSum (fun a => A i a * A j a) (a + 1) →
          Inv (a + 1) d := fun d hf hi' hj' hp' hs' => ⟨hM.congr hf, hi', hj', hp', hs'⟩
      by_cases hm : a + 1 < x.n
      case' pos => leaf_yes [Instance.input,inputArray_width]
      case' neg => leaf_no [Instance.input,inputArray_width]
      all_goals
        apply Wp.done
        refine ⟨by omega, ?_, ?_, rfl, rfl⟩
        · rw [← ha]
          simp only [hm, ite_true, ite_false]
        · apply hInv
          · intro b hb; leaf_norm []
          · leaf_norm [hi]
          · leaf_norm [hj]
          · leaf_norm []
          · leaf_norm []; exact hsumE.symm
  refine (dotSteps one m a c ha hpc ⟨hM, hi, hj, hp, hs⟩).mono ?_
  rintro k d ⟨hk,hpc',⟨_,_,_,_,hs'⟩,hpres⟩
  rw [prefixSum_full] at hs'
  exact ⟨hk,hpc',hs',hpres⟩

private def GramColInv (x : Instance) (A : ZMat x.t x.n)
    (c₀ : Config) (i : Fin x.t) (j : ℕ) (c : Config) : Prop :=
  GramData x A c ∧ c.mem leafRow = i.val ∧ c.mem leafColumn = j ∧
  c.mem leafRowOffset = i.val*x.n ∧ c.mem leafGramOffset = i.val*x.t ∧ PreservesRecord c₀ c

private theorem gramCompare (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V)
    (i j : Fin x.t) (hG : (x.G i j).natAbs ≤ V) (hS : (rowGram A i j).natAbs ≤ V)
    (c₀ c : Config) (hpc : c.pc = compareGramEntry leafAt) (hd : GramColInv x A c₀ i j.val c)
    (hs : c.mem leafSum = rowGram A i j) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 4 ∧ CheckExit (rowGram A i j = x.G i j)
        (if j.val+1 < x.t then testGramEntry leafAt else leafAt+64) leafReturn
        (GramColInv x A c₀ i (j.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,hcap,hgram,ht,hn,htn⟩ := leafAddresses haddr
  have hg := rowIndex_lt i.isLt j.isLt
  have hgv : (4 : ℤ) + (i.val : ℤ)*x.t+j.val ≤ V := by
    exact_mod_cast (show 4+i.val*x.t+j.val ≤ V by omega)
  have hg' : x.input (4+i.val*x.t+j.val) = x.G i j :=
    inputArray_gram x.n x.D x.B x.G i j
  rcases hd with ⟨hD,hi,hj,hro,hgo,hout⟩
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hi hj hro hgo hs
    subst pc
    refine Wp.loadInput (a := 4+i.val*x.t+j.val) (leaf_placed.fetch (i := 60) rfl)
      (by leaf_norm [hgo,hj]) (by leaf_fit [hgo,hj,hg']) (by leaf_fit []) ?_
    leaf_norm [hg']
    by_cases H : rowGram A i j = x.G i j
    swap
    · leaf_yes [hs]
      exact Wp.done ⟨by decide,Or.inr ⟨H,rfl⟩,⟨hout.1,hout.2⟩⟩
    · leaf_no [hs]
      leaf_compute [hj]
      refine Wp.jumpIf (leaf_placed.fetch (i := 63) rfl)
        (by leaf_fit [Instance.input,inputArray_height]) ?_
      apply Wp.done
      refine ⟨by decide,Or.inl ⟨H,?_,?_⟩,⟨hout.1,hout.2⟩⟩
      · leaf_norm [Instance.input,inputArray_height,Comparison.holds]
        have h : ((j.val : ℤ)+1 < x.t) ↔ j.val+1 < x.t := by exact_mod_cast Iff.rfl
        simp only [decide_eq_true_eq,h]
      · exact ⟨hD.congr (fun b hb => by leaf_norm []),by leaf_norm [hi],by leaf_norm [],
          by leaf_norm [hro],by leaf_norm [hgo],⟨hout.1,hout.2⟩⟩

private theorem gramColumnStep (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hf : GramFit x A V)
    (i : Fin x.t) (c₀ : Config) (j : Fin x.t) (c : Config)
    (hpc : c.pc = testGramEntry leafAt) (h : GramColInv x A c₀ i j.val c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 8+8*x.n ∧ CheckExit (rowGram A i j = x.G i j)
        (if j.val+1 < x.t then testGramEntry leafAt else leafAt+64) leafReturn
        (GramColInv x A c₀ i (j.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,hcap,hgram,ht,hn,htn⟩ := leafAddresses haddr
  have hmul := Nat.mul_le_mul_right x.n j.isLt.le
  have hmul' : (j.val : ℤ)*x.n ≤ V := by exact_mod_cast (show j.val*x.n ≤ V by omega)
  have hsum : (rowGram A i j).natAbs ≤ V := by
    have h := hf.2.2.1 i j x.n
    rw [prefixSum_full] at h
    exact h
  have cnt (c' : Config) (hpc' : c'.pc = compareGramEntry leafAt)
      (hd : GramColInv x A c₀ i j.val c') (hs : c'.mem leafSum = rowGram A i j) :
      Wp listingProgram x.input V LeafRegs c' fun k c'' =>
        k ≤ 4 ∧ CheckExit (rowGram A i j = x.G i j)
          (if j.val+1 < x.t then testGramEntry leafAt else leafAt+64) leafReturn
          (GramColInv x A c₀ i (j.val+1)) c'' ∧ PreservesRecord c₀ c'' :=
    gramCompare x A V haddr i j (hf.2.2.2 i j) hsum c₀ c' hpc' hd hs
  rcases h with ⟨hD,hi,hj,ho,hg,hout⟩
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hi hj ho hg
    subst pc
    leaf_compute [hj,Instance.input,inputArray_width]
    leaf_assign []
    leaf_assign []
    by_cases hz : x.n = 0
    · leaf_yes [Instance.input,inputArray_width,hz]
      refine Wp.mono (cnt _ rfl
        ⟨hD.congr (fun b hb => by leaf_norm []),by leaf_norm [hi],
          by leaf_norm [hj],by leaf_norm [ho],by leaf_norm [hg],⟨hout.1,hout.2⟩⟩ ?_) ?_
      · change (0 : ℤ) = ∑ a : Fin x.n, A i a*A j a
        exact (sum_eq_zero_of_length_zero hz _).symm
      · rintro k c' ⟨hk,hout',hr⟩
        exact ⟨by omega,hout',hr⟩
    · leaf_no [Instance.input,inputArray_width]
      have hsub : gramTermCells ⊆ LeafRegs := by
        intro b hb
        simp only [gramTermCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at hb ⊢
        omega
      refine wp_bind_run hsub (gramTerms x A V haddr i j hf.1 (hf.2.1 i j) (hf.2.2.1 i j)
        (x.n-1) 0 _ (by omega) rfl
        (hD.congr (fun b hb => by leaf_norm []))
        (by leaf_norm [ho]) rfl rfl (by simp [prefixSum])) ?_
      rintro k c' hr ⟨hk,hpc',hs,hR⟩
      have kept (b : ℕ) (hb : b ∉ gramTermCells) : c'.mem b = _ :=
        hr.mem_eq_of_notMem hb
      have keep (b : ℕ) (hb : b < 104 ∨ 128 ≤ b) : c'.mem b = mem b := by
        rw [kept _ (by
          simp only [gramTermCells, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega)]
        leaf_norm []
      have hdata : GramColInv x A c₀ i j.val c' := by
        refine ⟨hD.congr keep, ?_,?_,?_,?_,hR.1.trans hout.1,hR.2.trans hout.2⟩
        · rw [kept _ (by decide)]
          leaf_norm [hi]
        · rw [kept _ (by decide)]
          leaf_norm [hj]
        · rw [kept _ (by decide)]
          leaf_norm [ho]
        · rw [kept _ (by decide)]
          leaf_norm [hg]
      refine Wp.mono (cnt c' hpc' hdata hs) ?_
      rintro k' c'' ⟨hk',hc',hout'⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ x.n)] at hk
      exact ⟨by omega,hc',hout'⟩

private def GramRowInv (x : Instance) (A : ZMat x.t x.n)
    (c₀ : Config) (i : ℕ) (c : Config) : Prop :=
  GramData x A c ∧ c.mem leafRow = i ∧ PreservesRecord c₀ c

private theorem gramRowStep (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hf : GramFit x A V)
    (c₀ : Config) (i : Fin x.t) (c : Config)
    (hpc : c.pc = testGramRow leafAt) (h : GramRowInv x A c₀ i.val c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 5+x.t*(8+8*x.n) ∧ CheckExit (∀ j, rowGram A i j = x.G i j)
        (if i.val+1 < x.t then testGramRow leafAt else startEntryTest leafAt) leafReturn
        (GramRowInv x A c₀ (i.val+1)) c' ∧ PreservesRecord c₀ c' := by
  classical
  obtain ⟨hv,hcap,hgram,ht,hn,htn⟩ := leafAddresses haddr
  have hi := i.isLt
  have hi0 : 0 ≤ (i.val : ℤ)*x.n := by positivity
  have hi1 : 0 ≤ (i.val : ℤ)*x.t := by positivity
  have hiN : (i.val : ℤ)*x.n ≤ V := by
    have := Nat.mul_le_mul_right x.n hi.le
    exact_mod_cast (show i.val*x.n ≤ V by omega)
  have hiT : (i.val : ℤ)*x.t ≤ V := by
    have := Nat.mul_le_mul_right x.t hi.le
    exact_mod_cast (show i.val*x.t ≤ V by omega)
  rcases h with ⟨hD,hri,hout⟩
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hri
    subst pc
    leaf_compute [hri,Instance.input,inputArray_width]
    leaf_compute [hri,Instance.input,inputArray_height]
    leaf_assign []
    refine Wp.bind (checkLoop (J := GramColInv x A c₀ i)
      (gramColumnStep x A V haddr hf i c₀) (x.t-1) 0 _ (by omega) rfl ?_) ?_
    · exact ⟨hD.congr (fun b hb => by leaf_norm []),by leaf_norm [hri],rfl,rfl,rfl,
        ⟨hout.1,hout.2⟩⟩
    · intro k c' h
      have hk := h.1
      rw [show x.t-1+1 = x.t by omega] at hk
      rcases h.2 with ⟨⟨hpass,hpc',hD',hri',_,_,_,_⟩ | ⟨hfail,hpc'⟩, hrec⟩
      · cases c' with
        | mk pc' mem' written' records' current' =>
          dsimp only at hpc' hri'
          subst pc'
          leaf_compute [hri']
          refine Wp.jumpIf (leaf_placed.fetch (i := 65) rfl)
            (by leaf_fit [Instance.input,inputArray_height]) ?_
          apply Wp.done
          refine ⟨by omega,Or.inl ⟨fun j => hpass j (Nat.zero_le _),?_ ,
            hD'.congr (fun b hb => by leaf_norm []),by leaf_norm [],hrec⟩,hrec⟩
          leaf_norm [Instance.input,inputArray_height,Comparison.holds]
          have e : ((i.val : ℤ)+1 < x.t) ↔ i.val+1 < x.t := by exact_mod_cast Iff.rfl
          simp only [decide_eq_true_eq,e]
      · exact Wp.done ⟨by omega,Or.inr ⟨fun e => hfail (fun j _ => e j),hpc'⟩,hrec⟩

private theorem checkGram (x : Instance) (A : ZMat x.t x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hf : GramFit x A V)
    (c : Config) (hpc : c.pc = startGramTest leafAt) (hD : GramData x A c) :
    Wp listingProgram x.input V LeafRegs c fun k c' =>
      k ≤ 2+x.t*(5+x.t*(8+8*x.n)) ∧ CheckExit (rowGram A = x.G)
        (startEntryTest leafAt) leafReturn (fun _ => True) c' ∧ PreservesRecord c c' := by
  obtain ⟨hv,_,_,ht,_,_⟩ := leafAddresses haddr
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc
    subst pc
    let c₀ := Config.mk (startGramTest leafAt) mem written records current
    leaf_assign []
    by_cases ht0 : x.t = 0
    · leaf_yes [Instance.input,inputArray_height,ht0]
      refine Wp.done ⟨by omega,Or.inl ⟨Matrix.ext (fun a _ => ?_),rfl,trivial⟩,rfl,rfl⟩
      exfalso
      have hh := a.isLt
      omega
    · leaf_no [Instance.input,inputArray_height]
      refine Wp.mono (checkLoop (J := GramRowInv x A c₀)
        (gramRowStep x A V haddr hf c₀) (x.t-1) 0 _ (by omega) rfl
        ⟨hD.congr (fun b hb => by leaf_norm []),rfl,rfl,rfl⟩) ?_
      intro k c' h
      have hk := h.1
      rw [show x.t-1+1 = x.t by omega] at hk
      rcases h.2 with ⟨⟨hpass,hpc',_⟩ | ⟨hfail,hpc'⟩,hrec⟩
      · exact ⟨by omega,Or.inl ⟨Matrix.ext (fun i => hpass i (Nat.zero_le _)),hpc',trivial⟩,hrec⟩
      · exact ⟨by omega,Or.inr ⟨fun e => hfail (fun i _ j => congrFun (congrFun e i) j),hpc'⟩,hrec⟩

private theorem reconstruct (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hrt : P.r ≤ x.t) (hrn : P.r ≤ x.n)
    (hden : 0 < P.den) (hf : ReconstructionFit x P Q V)
    (c : Config) (hpc : c.pc = leafAt) (hM : NumState x P Q c)
    (hb : c.mem candidateBase = candidateStart x.t x.n) :
    LeafWp x V c fun k c' => k ≤ 3+x.t*(3+x.n*(11+10*P.r)) ∧
      CheckExit (∀ i j, ExactCell P Q i j) (startPivotTest leafAt) leafReturn
        (HoldsCandidate (P.candidate Q)) c' ∧ PreservesRecord c c' := by
  obtain ⟨hv,_,_,ht,hn,_⟩ := leafAddresses haddr
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc hb
    subst pc
    let c₀ := Config.mk leafAt mem written records current
    refine Wp.assign (Nat.add_zero leafAt ▸ leaf_placed.fetch (i := 0) rfl)
      (by leaf_fit []) (by leaf_fit []) ?_
    leaf_norm []
    by_cases ht0 : x.t = 0
    · leaf_yes [Instance.input,inputArray_height,ht0]
      have hempty : ∀ i : Fin x.t, False := fun i => (by have hh := i.isLt; omega)
      exact Wp.done ⟨by omega,
        Or.inl ⟨fun i _ => (hempty i).elim, rfl, fun i _ => (hempty i).elim⟩, rfl, rfl⟩
    · have ht0' : (x.t : ℤ) ≠ 0 := by exact_mod_cast ht0
      refine Wp.jumpIf_neg (leaf_placed.fetch (i := 1) rfl) ?_ ?_ ?_
      · simpa [Comparison.holds] using ht0'
      · leaf_fit [Instance.input,inputArray_height]
      by_cases hn0 : x.n = 0
      · leaf_yes [Instance.input,inputArray_width,hn0]
        have hempty : ∀ j : Fin x.n, False := fun j => (by have hh := j.isLt; omega)
        exact Wp.done ⟨by omega,
          Or.inl ⟨fun _ j => (hempty j).elim, rfl, fun _ j => (hempty j).elim⟩, rfl, rfl⟩
      · have hn0' : (x.n : ℤ) ≠ 0 := by exact_mod_cast hn0
        refine Wp.jumpIf_neg (leaf_placed.fetch (i := 2) rfl) ?_ ?_ ?_
        · simpa [Comparison.holds] using hn0'
        · leaf_fit [Instance.input,inputArray_width]
        refine Wp.mono (checkLoop (J := ReconstructRowInv x P Q c₀)
          (reconstructRowStep x P Q V haddr hrt hrn hden (by omega) hf c₀)
          (x.t-1) 0 _ (by omega) rfl
          ⟨hM.congr (fun b hb => by leaf_norm []),by leaf_norm [hb],rfl,?_ ,rfl,rfl⟩) ?_
        · intro a b h
          simp at h
        · intro k c' h
          have hk := h.1
          rw [show x.t-1+1 = x.t by omega] at hk
          rcases h.2 with ⟨⟨hpass,hpc',_,_,_,hpre',_⟩ | ⟨hfail,hpc'⟩, hrec⟩
          · exact ⟨by omega,Or.inl ⟨fun i => hpass i (Nat.zero_le _),hpc',
              fun i j => hpre' i j (rowIndex_lt i.isLt j.isLt)⟩,hrec⟩
          · exact ⟨by omega,Or.inr ⟨fun e => hfail (fun i _ => e i),hpc'⟩,hrec⟩

private def LeafAccepts (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) : Prop :=
  (∀ i j, ExactCell P Q i j) ∧ (∀ a j, P.candidate Q (P.row a) j = Q a j) ∧
  rowGram (P.candidate Q) = x.G ∧ (∀ i j, EntryOK x (P.candidate Q i j))

private theorem leafAccepts_iff (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) :
    LeafAccepts x P Q ↔ P.verify x.D (some x.E) x.G Q (P.candidate Q) := by
  constructor
  · rintro ⟨hdiv,hpivot,hGram,hEntries⟩
    refine ⟨Matrix.ext hdiv,Matrix.ext hpivot,hGram,hEntries⟩
  · rintro ⟨hdiv,hpivot,hGram,hEntries⟩
    exact ⟨fun i j => congrFun (congrFun hdiv i) j,
      fun a j => congrFun (congrFun hpivot a) j,hGram,hEntries⟩

private theorem checked_of_accepts (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) :
    letI := Classical.propDecidable (LeafAccepts x P Q)
    Leaf.checked P x.D x.E x.G Q = if LeafAccepts x P Q then some (P.candidate Q) else none := by
  classical
  have tested := Leaf.test_iff P x.D x.E x.G Q
  rw [Leaf.checked_eq,Plan.checked]
  by_cases h : (Leaf.test P x.D x.E Q).eval x.E x.G [] = 1
  · have hv := tested.mp h
    simp only [ite_eq_left hv,ite_eq_left ((leafAccepts_iff x P Q).mpr hv)]
  · have hv : ¬ P.verify x.D (some x.E) x.G Q (P.candidate Q) := fun h' => h (tested.mpr h')
    simp only [ite_eq_right hv,ite_eq_right (fun h' => hv ((leafAccepts_iff x P Q).mp h'))]

private def leafStepCount (x : Instance) (r : ℕ) : ℕ :=
  (3+x.t*(3+x.n*(11+10*r)))+(3+r*(6+7*x.n))+
    (2+x.t*(5+x.t*(8+8*x.n)))+(4+10*(x.t*x.n))+1

private theorem leaveRejected (x : Instance) (V : ℕ) (hV : 1024 ≤ V) (c : Config)
    (hpc : c.pc = leafReturn) :
    LeafWp x V c fun k c' => k = 1 ∧ c'.pc = Search.returnToParent pivotBody ∧
      PreservesRecord c c' := by
  cases c with
  | mk pc mem written records current =>
    dsimp only at hpc
    subst pc
    refine Wp.jump (leaf_placed.fetch (i := 89) rfl)
      (by have : Search.returnToParent (pivotSearchAt + Search.pivotStart.length) ≤ 1024 := by
            rw [pivotSearchAt_eq]; decide
          omega) ?_
    exact Wp.done ⟨rfl,rfl,rfl,rfl⟩

private theorem leafRun (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n)
    (V : ℕ) (haddr : writerAddressLimit x.t x.n ≤ V) (hE : x.E ≤ V)
    (hcert : P.Certified x.n x.G) (hf : ReconstructionFit x P Q V)
    (hg : GramFit x (P.candidate Q) V)
    (c : Config) (hpc : c.pc = leafAt) (hM : NumState x P Q c)
    (hbase : c.mem candidateBase = candidateStart x.t x.n)
    (hpbase : c.mem pivotRowsBase = eliminationStart x.n)
    (hrows : ∀ a : Fin P.r, c.mem (eliminationStart x.n+a.val) = (P.row a).val)
    (hentry : c.mem entryLimit = x.E) :
    LeafWp x V c fun k c' =>
      k ≤ leafStepCount x P.r ∧ PreservesRecord c c' ∧
      CheckExit (LeafAccepts x P Q) (startOutput leafAt) (Search.returnToParent pivotBody)
        (fun c' => HoldsCandidate (P.candidate Q) c' ∧ c'.mem leafCells = x.t*x.n) c' := by
  classical
  obtain ⟨hv,_,_,_,_,_⟩ := leafAddresses haddr
  have hrt : P.r ≤ x.t := by simpa using Fintype.card_le_of_injective P.row hcert.2.2.1
  let A := P.candidate Q
  have doneReject (c' : Config) (hp : c'.pc = leafReturn) (hrec : PreservesRecord c c')
      (hbad : ¬ LeafAccepts x P Q) :
      LeafWp x V c' (fun k c'' => k = 1 ∧ PreservesRecord c c'' ∧
        CheckExit (LeafAccepts x P Q) (startOutput leafAt) (Search.returnToParent pivotBody)
          (fun c' => HoldsCandidate A c' ∧ c'.mem leafCells = x.t*x.n) c'') :=
    Wp.mono (leaveRejected x V hv c' hp) fun _ _ ⟨hk,hpc',hr⟩ =>
      ⟨hk,⟨hr.1.trans hrec.1,hr.2.trans hrec.2⟩,Or.inr ⟨hbad,hpc'⟩⟩
  obtain ⟨k₁,c₁,hr₁,hk₁,hs₁,hrec₁⟩ :=
    reconstruct x P Q V haddr hrt hcert.2.1 hcert.1 hf c hpc hM hbase
  have go : LeafWp x V c₁ (fun k c' => k₁+k ≤ leafStepCount x P.r ∧
      PreservesRecord c c' ∧ CheckExit (LeafAccepts x P Q) (startOutput leafAt)
        (Search.returnToParent pivotBody) (fun c' => HoldsCandidate A c' ∧
          c'.mem leafCells = x.t*x.n) c') := by
    rcases hs₁ with ⟨hdiv,hpc₁,hA⟩ | ⟨hbad,hpc₁⟩
    swap
    · refine Wp.mono (doneReject c₁ hpc₁ hrec₁ (fun h => hbad h.1)) ?_
      rintro k c' ⟨hk,hp,hret⟩
      exact ⟨by unfold leafStepCount; omega,hp,hret⟩
    have hM₁ := numState_of_leafRun hr₁ hM hrt hcert.2.1
    have low (a : ℕ) (ha : a < 104) : c₁.mem a = c.mem a :=
      hr₁.mem_eq_of_notMem (phaseCandidate_notMem x a
        (by unfold candidateStart eliminationStart; omega) (.inl ha))
    have hrws (a : Fin P.r) : c₁.mem (eliminationStart x.n+a.val) = (P.row a).val := by
      rw [hr₁.mem_eq_of_notMem (phaseCandidate_notMem x _ (by
        unfold candidateStart
        have := a.isLt
        omega) (.inr (by unfold eliminationStart; omega)))]
      exact hrows a
    have hDS : PivotTestData x P Q A c₁ := ⟨hM₁.1,(low _ (by decide)).trans hpbase,
      hM₁.2.2.2.1,(low _ (by decide)).trans hbase,hrws,hM₁.2.2.2.2.2,hA⟩
    refine wp_bind_run (leafRegs_subset x)
      (checkPivotRows x P Q A V haddr hrt hf.2.2.1 hg.1 c₁ hpc₁ hDS) ?_
    intro k₂ c₂ hr₂ h
    have hk₂ := h.1
    have hrec₂ : PreservesRecord c c₂ := ⟨h.2.2.1.trans hrec₁.1,h.2.2.2.trans hrec₁.2⟩
    rcases h.2.1 with ⟨hPivot,hpc₂,_⟩ | ⟨hbad,hpc₂⟩
    swap
    · refine Wp.mono (doneReject c₂ hpc₂ hrec₂ (fun h => hbad h.2.1)) ?_
      rintro k c' ⟨hk,hp,hret⟩
      exact ⟨by unfold leafStepCount; omega,hp,hret⟩
    have hGramD : GramData x A c₂ := (show GramData x A c₁ from ⟨hDS.2.2.2.1,hA⟩).congr
      (regRun_mem hr₂)
    refine wp_bind_run (leafRegs_subset x) (checkGram x A V haddr hg c₂ hpc₂ hGramD) ?_
    intro k₃ c₃ hr₃ h
    have hk₃ := h.1
    have hrec₃ : PreservesRecord c c₃ := ⟨h.2.2.1.trans hrec₂.1,h.2.2.2.trans hrec₂.2⟩
    rcases h.2.1 with ⟨hGram,hpc₃,_⟩ | ⟨hbad,hpc₃⟩
    swap
    · refine Wp.mono (doneReject c₃ hpc₃ hrec₃ (fun h => hbad h.2.2.1)) ?_
      rintro k c' ⟨hk,hp,hret⟩
      exact ⟨by unfold leafStepCount; omega,hp,hret⟩
    have hDA := hGramD.congr (regRun_mem hr₃)
    have hE₃ : c₃.mem entryLimit = x.E := by
      rw [regRun_mem hr₃ _ (by decide),regRun_mem hr₂ _ (by decide),low _ (by decide)]
      exact hentry
    let g : Fin (x.t*x.n) → ℤ := fun a => A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    have hd (a : Fin (x.t*x.n)) : c₃.mem (candidateStart x.t x.n+a.val) = g a := by
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
      simp only [g,Equiv.symm_apply_apply]
      change c₃.mem (candidateStart x.t x.n+(j.val+x.n*i.val)) = _
      rw [show candidateStart x.t x.n+(j.val+x.n*i.val) =
        candidateStart x.t x.n+i.val*x.n+j.val by ring]
      exact hDA.2 i j
    refine wp_bind_run (leafRegs_subset x)
      (checkEntries x g V haddr hE (fun a => hg.1 _ _) c₃ hpc₃ hDA.1 hE₃ hd) ?_
    intro k₄ c₄ hr₄ h
    have hk₄ := h.1
    have hrec₄ : PreservesRecord c c₄ := ⟨h.2.2.1.trans hrec₃.1,h.2.2.2.trans hrec₃.2⟩
    rcases h.2.1 with ⟨hEntries,hpc₄,hcells⟩ | ⟨hbad,hpc₄⟩
    · apply Wp.done
      refine ⟨by unfold leafStepCount; omega,hrec₄,Or.inl ⟨⟨hdiv,hPivot,hGram,?_⟩,hpc₄,
        (hDA.congr (regRun_mem hr₄)).2,hcells⟩⟩
      intro i j
      simpa only [g,Equiv.symm_apply_apply] using hEntries (finProdFinEquiv (i,j))
    · refine Wp.mono (doneReject c₄ hpc₄ hrec₄ (fun h => hbad fun a => h.2.2.2 _ _)) ?_
      rintro k c' ⟨hk,hp,hret⟩
      exact ⟨by unfold leafStepCount; omega,hp,hret⟩
  obtain ⟨k,c',hr,h⟩ := go
  exact ⟨k₁+k,c',hr₁.trans hr,h⟩

private theorem leafCharge (x : Instance) (P : Plan x.t) (Q : ZMat P.r x.n) :
    8 + 10*(P.r*x.n) + leafStepCount x P.r ≤
      Leaf.accessOps x.t x.n * (Leaf.test P x.D x.E Q).ops 0 := by
  have haccess : 32 ≤ Leaf.accessOps x.t x.n := by unfold Leaf.accessOps; omega
  apply le_trans ?_ (Nat.mul_le_mul_right _ haccess)
  cases hD : x.D <;>
    simp only [leafStepCount,Leaf.test,Leaf.bounded,Leaf.num,Leaf.cell,Leaf.freshGram,letter,
      Expr.ops,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] <;>
    ring_nf <;> omega

private theorem pivot_width_le_leaf (x : Instance) (P : Plan x.t) (hrt : P.r ≤ x.t) :
    (Route.pivot P).W ≤ Leaf.leafWordBits x.t x.n x.b x.bc := by
  let G := x.G.submatrix P.row P.row
  have hg : maxEntry G ≤ maxEntry x.G := by
    unfold maxEntry
    exact Finset.sup_le (fun i _ => Finset.sup_le (fun j _ => entry_le x.G (P.row i) (P.row j)))
  have hb : gramBits G ≤ x.b := by
    unfold gramBits
    exact Nat.clog_mono_right _ (by omega)
  have hmul := Nat.mul_le_mul_right x.n (Nat.add_le_add_right hb 2)
  have hbc : (x.b+2)*x.n ≤ x.bc := by
    have h₁ : x.n ≤ 4*(x.t+x.n+2) := by omega
    have h₂ : x.b+2 ≤ x.b+x.t+2 := by omega
    have h := Nat.mul_le_mul h₁ h₂
    change _ ≤ 4*(x.t+x.n+2)*(x.b+x.t+2)+4
    rw [Nat.mul_comm (x.b+2)]
    omega
  change wordBits P.r x.n (gramBits G) ≤ Leaf.leafWordBits x.t x.n x.b x.bc
  unfold wordBits coreWidth Leaf.leafWordBits
  omega

private theorem leaf_preserves {x : Instance} {P : Plan x.t} {p : List ℕ} {V k : ℕ}
    {c c' : Config} (h : Runs listingProgram x.input V (Phase.leaf.cells x.t x.n) c k c')
    (hf : SearchState (.pivot P) p c) (hc' : c'.current = []) :
    SearchState (.pivot P) p c' ∧ KeepsPrefix (.pivot P) p c c' := by
  have hr := (Elimination.certifiedPlan_sound hf.1.1.2.2.1).2.1
  have keep : KeepsPrefix (.pivot P) p c c' := by
    intro a ha
    apply h.mem_eq_of_notMem
    have hmul := Nat.mul_le_mul_right x.n (hf.2.2.1.trans hr)
    simp only [Route.stack,Finset.mem_Ico] at ha
    unfold pivotStackStart at ha
    rw [Nat.mul_assoc 2] at ha
    apply phaseCandidate_notMem
    · unfold candidateStart eliminationStart
      rw [Nat.mul_assoc 4]
      omega
    · right; omega
  refine ⟨searchState_of_mem hf hc' ?_ ?_ ?_ keep,keep⟩
  · intro a ha
    apply h.mem_eq_of_notMem
    apply phaseCandidate_notMem
    · unfold candidateStart eliminationStart
      omega
    · left; omega
  · apply h.mem_eq_of_notMem
    apply phaseCandidate_notMem
    · unfold candidateStart eliminationStart
      omega
    · exact Or.inl (by decide)
  · intro a _ ha _
    exact h.mem_eq_of_notMem ha

/-- Reconstruct and check a pivot leaf. The successful exit holds the checked candidate. -/
theorem leaf_check_contract : LeafCheckContract := by
  intro x P p c r Q W hpc hf hp hgood leafSpace
  let Vr := 2^r.W-1
  let V := 2^W-1
  have hP : x.elimination.plan = some P := hf.1.1.2.2.1
  have hcert := Elimination.certifiedPlan_sound hP
  have hr := hcert.2.1
  have ht : P.r ≤ x.t := by simpa using Fintype.card_le_of_injective P.row hcert.2.2.1
  have haddr' : writerAddressLimit x.t x.n ≤ V := by
    apply Nat.le_sub_one_of_lt
    apply writerAddressLimit_lt_pow
    dsimp [W,Leaf.leafWordBits]
    omega
  obtain ⟨hQ,k₁,c₁,hR₁,ht₁,hpc₁,hf₁,hn,hrec₁⟩ := preparePivotLeaf x P p c hpc hf hp
  have he := hf₁.1.1.2.1
  have hb : c₁.mem candidateBase = candidateStart x.t x.n := he.2.2.2.2.2.2.2.2.2.2.2.1
  have hplan := hf₁.1.1.2.2.2.1
  have hpb : c₁.mem pivotRowsBase = eliminationStart x.n := he.2.2.2.2.2.2.1
  have hrows (a : Fin P.r) : c₁.mem (eliminationStart x.n+a.val) = (P.row a).val := by
    have e := hplan.2.2.2.2.1 a
    change c₁.mem ((c₁.mem pivotRowsBase).toNat+a.val) = _ at e
    simpa only [hpb,Int.toNat_natCast] using e
  obtain ⟨hnum,hg,hE⟩ := leafFit x P Q hP hQ
  obtain ⟨k₂,c₂,hR₂,ht₂,hrec₂,hout⟩ :=
    leafRun x P Q V haddr' hE hcert hnum hg c₁ hpc₁ hn hb hpb hrows he.1.2.2.2
  have hcur₂ := hrec₂.1.trans hf₁.2.1
  obtain ⟨hf₂,hkeep₂⟩ := leaf_preserves hR₂ hf₁ hcur₂
  have hkeep₁ : KeepsPrefix r p c c₁ := by
    intro a ha
    exact hR₁.mem_eq_of_notMem (fun hmem => (copyCell_bound hr p hp a hmem).2 ha)
  have hkeep : KeepsPrefix r p c c₂ := fun a ha => (hkeep₂ a ha).trans (hkeep₁ a ha)
  have hsp₁ : (CopyCells P.r x.n).card*(bits (Vr : ℤ)+1) ≤ (r.W+1)*(25+P.r*x.n) :=
    (Nat.mul_le_mul (copyCard ..)
      (Nat.add_le_add_right bits_pow_sub_one 1)).trans_eq (Nat.mul_comm ..)
  have hsp₂ : (Phase.leaf.cells x.t x.n).card*(bits (V : ℤ)+1) ≤ leafSpace := by
    have hs : 24+x.t*x.n ≤ 32+x.t*x.t+x.t*x.n+P.r*x.n+4*Leaf.leafOps P x.D x.E Q := by omega
    unfold leafSpace Leaf.leafSpace
    exact (Nat.mul_le_mul ((leaf_card x).trans hs)
      (Nat.add_le_add_right bits_pow_sub_one 1)).trans_eq (Nat.mul_comm ..)
  let S₀ := space x.input x.size c
  let S₁ := (r.W+1)*(25+P.r*x.n)
  let S := S₀+leafSpace+S₁
  have w₁ := hR₁.within (size := x.size) (show S₀+(CopyCells P.r x.n).card*(bits (Vr : ℤ)+1) ≤ S₀+S₁
    by omega)
  have hstart₂ : space x.input x.size c₁ ≤ S₀+S₁ := by
    simpa only [w₁.reach] using w₁.space_le k₁ le_rfl
  have w₂ := hR₂.within (size := x.size) (show space x.input x.size c₁+
      (Phase.leaf.cells x.t x.n).card*(bits (V : ℤ)+1) ≤ S by dsimp [S]; omega)
  let T₁ := k₁*(bits (Vr : ℤ)+1)^2
  let T₂ := k₂*(bits (V : ℤ)+1)^2
  have w := (show Within listingProgram x.input x.size c k₁ T₁ S c₁ from
    ⟨w₁.reach, w₁.defined, w₁.time_le,
      fun j hj => (w₁.space_le j hj).trans (by dsimp [S]; omega)⟩).trans w₂
  have htime : T₁+T₂ ≤ (W+1)^2 * Leaf.accessOps x.t x.n * (Leaf.test P x.D x.E Q).ops 0 := by
    have h₁ : (bits (Vr : ℤ)+1)^2 ≤ (W+1)^2 :=
      Nat.pow_le_pow_left
        (Nat.add_le_add_right (bits_pow_sub_one.trans (pivot_width_le_leaf x P ht)) 1) _
    have h₂ : (bits (V : ℤ)+1)^2 ≤ (W+1)^2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right bits_pow_sub_one 1) _
    have hK : k₁+k₂ ≤ Leaf.accessOps x.t x.n * (Leaf.test P x.D x.E Q).ops 0 :=
      (Nat.add_le_add ht₁ ht₂).trans (leafCharge x P Q)
    calc _ ≤ k₁*(W+1)^2+k₂*(W+1)^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
         _ = (k₁+k₂)*(W+1)^2 := (Nat.add_mul ..).symm
         _ ≤ _ := by
          rw [Nat.mul_assoc, Nat.mul_comm ((W+1)^2)]
          exact Nat.mul_le_mul_right _ hK
  refine ⟨k₁+k₂,c₂,⟨w.reach,w.defined,w.time_le.trans htime,w.space_le⟩,?_,
    ⟨hf₂,hkeep,hrec₂.2.trans hrec₁.2,?_⟩,?_⟩
  · intro j hj a
    have copy_writes {s : Config} (he : Agrees (CopyCells P.r x.n) Vr c s) :
        SearchWrites r p leafSpace c s := by
      intro b
      rcases he b with he | ⟨hmem,hw,hbound⟩
      · exact Or.inl he
      · have hb := copyCell_bound hr p hp b hmem
        exact Or.inr ⟨hw, Or.inl ⟨hb.1, hb.2,
          Nat.add_le_add_right ((bits_le_of_mem hbound).trans bits_pow_sub_one) 1⟩⟩
    by_cases hle : j ≤ k₁
    · exact copy_writes (hR₁.agrees j hle) a
    · obtain ⟨d,rfl⟩ : ∃ d, j = k₁+d := ⟨j-k₁,by omega⟩
      rw [iterate_shift,hR₁.iterate]
      have ha := hR₂.agrees d (by omega) a
      have hcopy := hR₁.agrees k₁ le_rfl
      rw [hR₁.iterate] at hcopy
      have hb := copy_writes hcopy a
      rcases ha with ⟨hm,hw⟩ | ⟨hmem,hw,hbound⟩
      · rcases hb with ⟨hm',hw'⟩ | ⟨hw',hgood⟩
        · exact Or.inl ⟨hm.trans hm',hw.trans hw'⟩
        · exact Or.inr ⟨hw.mpr hw',by rwa [hm]⟩
      · have hl : 0 < leafSpace := by unfold leafSpace Leaf.leafSpace; positivity
        exact Or.inr ⟨hw,Or.inr ⟨hl,hmem,
          Nat.add_le_add_right ((bits_le_of_mem hbound).trans bits_pow_sub_one) 1⟩⟩
  · classical
    rw [checked_of_accepts]
    rcases hout with ⟨hs,hpc₂,hcand,hlen⟩ | ⟨hn,hpc₂⟩
    · simpa only [ite_eq_left hs] using And.intro hpc₂ (And.intro hcand hlen)
    · rw [ite_eq_right hn]
      change c₂.pc = Search.returnToParent pivotBody
      exact hpc₂
  · intro j hj
    have hcopy : depth ∉ CopyCells P.r x.n := by
      simp [CopyCells, depth, pivotMatrixStart, pivotGramBase, Finset.mem_Ico]
      omega
    have hleaf : depth ∉ Phase.leaf.cells x.t x.n := by
      simp [Phase.cells, Phase.registerBounds, Phase.arrays, depth,
        candidateStart, eliminationStart, Finset.mem_Ico]
      omega
    have hd := hf.2.2.2.2.2.2.1
    by_cases h : j ≤ k₁
    · exact ((hR₁.agrees j h depth).resolve_right (fun hm => hcopy hm.1)).1.trans hd
    · obtain ⟨d, rfl⟩ : ∃ d, j = k₁ + d := ⟨j - k₁, by omega⟩
      rw [iterate_shift, hR₁.iterate]
      exact ((hR₂.agrees d (by omega) depth).resolve_right (fun hm => hleaf hm.1)).1.trans
        ((hR₁.mem_eq_of_notMem hcopy).trans hd)

end HadamardCount.Listing.Machine
