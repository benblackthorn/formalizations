/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Contracts
import HadamardCount.Listing.Machine.Refinement

/-!
# Elimination with and without fuel

The checked operations return the same optional results once enough fuel is available.
The certificate adds its terms from the last to the first in both computations.
-/

public section

namespace HadamardCount.Listing.Machine
open Listing.Elimination

private def Erases {α β : Type} (p : FuelM α) (f : α → β) (o : Option β) : Prop :=
  ∃ u v, v.map f = o ∧ ∀ g ≥ u, (p.run g).1 = v ∧ (p.run g).2.val = g - u

private theorem eraseInstr {α β : Type} (n : ℕ) (v : Option α) (f : α → β) :
    Erases (instr n (fun _ => v)) f (v.map f) :=
  ⟨n, v, rfl, fun g hg => by simp [instr, hg]⟩

private theorem eraseInstrId {α : Type} (n : ℕ) (v : Option α) :
    Erases (instr n (fun _ => v)) id v :=
  by simpa using eraseInstr n v id

private theorem erasePure {α β : Type} (a : α) (f : α → β) :
    Erases (pure a) f (some (f a)) :=
  ⟨0, some a, rfl, fun _ _ => by simp [pure, FuelM.pure]⟩

private theorem eraseBind {α β γ δ : Type} {p : FuelM α} {q : α → FuelM β}
    {f : α → γ} {h : β → δ} {o : Option γ} {r : γ → Option δ}
    (hp : Erases p f o) (hq : ∀ a, o = some (f a) → Erases (q a) h (r (f a))) :
    Erases (p >>= q) h (o.bind r) := by
  obtain ⟨u, v, hv, H⟩ := hp
  cases v with
  | none =>
    subst o
    refine ⟨u, none, rfl, fun g hg => ?_⟩
    obtain ⟨hvalue, hspent⟩ := H g hg
    change ((FuelM.bind p q).run g).1 = _ ∧ ((FuelM.bind p q).run g).2.val = _
    simp [FuelM.bind, hvalue, hspent]
  | some a =>
    obtain ⟨t, w, hw, K⟩ := hq a hv.symm
    refine ⟨u + t, w, ?_, fun g hg => ?_⟩
    · simpa [← hv] using hw
    obtain ⟨hvalue, hspent⟩ := H g (by omega)
    obtain ⟨K1, K2⟩ := K (p.run g).2.val (by omega)
    change ((FuelM.bind p q).run g).1 = _ ∧ ((FuelM.bind p q).run g).2.val = _
    simpa [FuelM.bind, hvalue, hspent, Nat.sub_sub] using And.intro K1 K2

private theorem eraseBindId {α β δ : Type} {p : FuelM α} {q : α → FuelM β}
    {h : β → δ} {o : Option α} {r : α → Option δ}
    (hp : Erases p id o) (hq : ∀ a, o = some a → Erases (q a) h (r a)) :
    Erases (p >>= q) h (o.bind r) :=
  eraseBind hp hq

private theorem eraseThen {α β δ : Type} {p : FuelM α} {q : α → FuelM β}
    {h : β → δ} {a : α} {o : Option δ}
    (hp : Erases p id (some a)) (hq : Erases (q a) h o) :
    Erases (p >>= q) h o :=
  eraseBindId (r := fun _ => o) hp (fun _ he => Option.some.inj he ▸ hq)

private theorem eraseFail {α β : Type} (f : α → β) : Erases fail f none :=
  eraseInstr 1 none f

private theorem eraseNone {α β γ δ : Type} {p : FuelM α} {q : α → FuelM β}
    {f : α → γ} {h : β → δ} (hp : Erases p f none) :
    Erases (p >>= q) h none :=
  eraseBind (r := fun _ => none) hp (by simp)

private theorem eraseCheck {P : Prop} [Decidable P] (h : P) :
    Erases (checkP P) id (some ⟨h⟩) := by
  simpa [checkP, h] using eraseInstr 2 (some (PLift.up h)) id

private theorem eraseCheckFalse {P : Prop} [Decidable P] (h : ¬ P) :
    Erases (checkP P) id none := by
  simpa [checkP, h] using eraseInstr 2 (none : Option (PLift P)) id

private theorem eraseRead {m b : ℕ} (A : Grid m b) (i j : ℕ) :
    Erases (A.read i j) id (EliminationOption.read A i j) := by
  unfold Grid.read EliminationOption.read
  simpa using eraseInstr 5 _ id

private theorem eraseInput {m b : ℕ} (G : ZMat m m) (i j : ℕ) :
    Erases (inputWord (b := b) G i j) id (EliminationOption.inputWord b G i j) := by
  unfold inputWord EliminationOption.inputWord
  split <;> rename_i hi
  · split <;> rename_i hj
    · unfold checked EliminationOption.word
      simpa using eraseInstr 5 _ id
    · exact eraseFail id
  · exact eraseFail id

private theorem eraseUpdate {m b : ℕ} (A : Grid m b) (k : ℕ) (p d : Word b) (i j : ℕ) :
    Erases (do
      let x ← A.read i j
      let a ← A.read i k
      let c ← A.read k j
      quotient p x a c d) id (EliminationOption.update A k p d i j) := by
  unfold EliminationOption.update
  apply eraseBindId (eraseRead A i j)
  intro x _
  apply eraseBindId (eraseRead A i k)
  intro a _
  apply eraseBindId (eraseRead A k j)
  intro c _
  unfold quotient EliminationOption.word
  simpa using eraseInstr 12 _ id

private theorem eraseFill {α : Type} (p : ℕ → FuelM α) (o : ℕ → Option α)
    (k : ℕ) (h : ∀ i < k, Erases (p i) id (o i)) :
    Erases (fill p k) id (Vector.ofFnM fun i : Fin k => o i.val) := by
  induction k with
  | zero => simpa [fill] using erasePure (#v[] : Vector α 0) id
  | succ k ih =>
    rw [Vector.ofFnM_succ]
    change Erases ((fill p k) >>= fun v => (p k) >>= fun a =>
      instr (k + 4) (fun _ => some (v.push a))) id _
    apply eraseBindId (ih (fun i hi => h i (by omega)))
    intro v _
    apply eraseBindId (h k (by omega))
    intro a _
    simpa using eraseInstr (k + 4) (some (v.push a)) id

private theorem eraseLoop {α : Type} (p : ℕ → α → FuelM α) (k : ℕ)
    (o : Fin k → α → Option α) (s : α)
    (h : ∀ (i : Fin k) a, Erases (p i.val a) id (o i a)) :
    Erases (loop p k s) id ((List.finRange k).foldlM (fun a i => o i a) s) := by
  induction k with
  | zero => simpa [loop] using erasePure s id
  | succ k ih =>
    rw [List.finRange_succ_last, List.foldlM_append, List.foldlM_map]
    change Erases (loop p k s >>= fun a => instr 3 (fun _ => some ()) >>= fun _ => p k a)
      id _
    apply eraseBindId (ih (fun i => o i.castSucc) (fun i => h i.castSucc))
    intro a _
    simp only [List.foldlM_cons, List.foldlM_nil]
    change Erases _ id ((o (Fin.last k) a).bind some)
    have hb : (o (Fin.last k) a).bind some = o (Fin.last k) a := by
      cases o (Fin.last k) a <;> rfl
    rw [hb]
    apply eraseThen
    · exact eraseInstrId 3 (some ())
    · exact h (Fin.last k) a

private theorem eraseGrid {m b : ℕ} (r c : ℕ) (p : ℕ → ℕ → FuelM (Word b))
    (o : ℕ → ℕ → Option (Word b)) (h : ∀ i j, Erases (p i j) id (o i j)) :
    Erases (grid (m := m) r c p) id (EliminationOption.grid r c o) := by
  unfold grid EliminationOption.grid
  split <;> rename_i hs
  · apply eraseThen (by simpa using eraseInstr 3 (some (PLift.up hs)) id)
    apply eraseBindId
    · apply eraseFill _ (fun i => o (i / c) (i % c))
      intro i _
      apply eraseThen (by simpa using eraseInstr 3 (some (i / c, i % c)) id)
      exact h _ _
    · intro a _
      exact erasePure _ id
  · exact eraseNone (by simpa using eraseInstr 3 (none : Option (PLift (r ≤ m ∧ c ≤ 2 * m))) id)

private theorem eraseSelectOne {m b : ℕ} (n : ℕ) (s : Schur m b) (k : Fin m) :
    Erases (selectOne n k s) id (EliminationOption.selectOne n s k) := by
  unfold selectOne EliminationOption.selectOne
  apply eraseThen (eraseCheck k.isLt)
  apply eraseBindId (eraseRead s.table k k)
  intro p _
  apply eraseThen (by simpa using eraseInstr 4 (some (compare p.val 0)) id)
  by_cases hn : p.val < 0
  · have hc : compare p.val (0 : ℤ) = .lt := Int.compare_eq_lt.mpr hn
    simpa [hn, hc] using (eraseFail (id : Schur m b → Schur m b))
  by_cases hz : p.val = 0
  · simpa [hn, hz] using erasePure s id
  have hc : compare p.val (0 : ℤ) = .gt := Int.compare_eq_gt.mpr (by omega)
  simp only [hn, hz, hc, ite_false]
  split <;> rename_i hs
  · apply eraseThen (eraseCheck hs)
    apply eraseThen (by simpa using eraseInstr (s.pivots.size + 4) (some (s.pivots.push k)) id)
    apply eraseBindId (eraseGrid m m _ _ (eraseUpdate s.table k p s.prev))
    intro A _
    exact erasePure _ id
  · exact eraseNone (eraseCheckFalse hs)

private theorem eraseSelect {m : ℕ} (n b : ℕ) (G : ZMat m m) :
    Erases (select (b := b) n G) id (EliminationOption.select n b G) := by
  unfold select EliminationOption.select
  apply eraseBindId (eraseGrid m m _ _ (eraseInput G))
  intro A _
  apply eraseBindId (eraseLoop _ _ _ _ (fun k s => eraseSelectOne n s k))
  intro s _
  exact erasePure _ id

private theorem eraseJordanStep {m b : ℕ} (r : ℕ) (k : Fin r) (A : Grid m b × Word b) :
    Erases (gaussJordanStep r k A) id (EliminationOption.gaussJordanStep r A k) := by
  unfold gaussJordanStep EliminationOption.gaussJordanStep
  apply eraseBindId (eraseRead A.1 k k)
  intro p _
  split <;> rename_i hp
  · apply eraseThen (eraseCheck hp)
    apply eraseBindId
    · apply eraseGrid
      intro i j
      unfold gaussJordanCell
      apply eraseThen
        (by simpa using eraseInstr 3 (some (decide (i = k.val), decide (j = k.val))) id)
      by_cases hi : i = k.val
      · simpa [hi] using eraseRead A.1 i j
      · by_cases hj : j = k.val
        · simpa [hi, hj] using erasePure (Word.zero b) id
        · simpa [hi, hj] using eraseUpdate A.1 k p A.2 i j
    · intro Y _
      exact erasePure _ id
  · exact eraseNone (eraseCheckFalse hp)

private theorem eraseAugmentedEntry {m b : ℕ} (G : ZMat m m) (rows : Array (Fin m)) (i j : ℕ) :
    Erases (do
      let ri ← getRow rows i
      let col ← instr 4 (fun _ => some (decide (j < rows.size), j - rows.size))
      if col.1 then
        let rj ← getRow rows j
        inputWord G ri.val rj.val
      else inputWord G ri.val col.2) id
      (do
        let ri ← rows[i]?
        let c ← if j < rows.size then rows[j]?.map Fin.val else some (j - rows.size)
        EliminationOption.inputWord b G ri.val c) := by
  apply eraseBindId (by simpa [getRow] using eraseInstr 2 rows[i]? id)
  intro ri _
  apply eraseThen (by simpa using eraseInstr 4 (some (decide (j < rows.size), j - rows.size)) id)
  by_cases h : j < rows.size
  · simp only [h, ite_true, decide_true]
    change Erases _ id ((rows[j]?.map Fin.val).bind _)
    rw [Option.bind_map]
    apply eraseBindId (by simpa [getRow] using eraseInstr 2 rows[j]? id)
    intro rj _
    exact eraseInput G ri rj
  · simpa [h] using eraseInput G ri (j - rows.size)

private theorem eraseProposal {m : ℕ} (b n : ℕ) (G : ZMat m m) :
    Erases (propose b n G) id (do
      let rows ← EliminationOption.select n b G
      let A ← EliminationOption.proposalGrid n b G rows
      let Y ← EliminationOption.gaussJordan rows.size A
      EliminationOption.numerators rows Y.1 Y.2) := by
  unfold propose
  apply eraseBindId (eraseSelect n b G)
  intro rows _
  by_cases hr : rows.size ≤ m ∧ rows.size ≤ n
  · rw [EliminationOption.proposalGrid, ite_eq_left hr]
    apply eraseThen (eraseCheck hr)
    apply eraseBindId (eraseGrid _ _ _ _ (eraseAugmentedEntry G rows))
    intro A _
    unfold EliminationOption.gaussJordan
    apply eraseBindId (eraseLoop _ _ _ _ (fun k s => eraseJordanStep rows.size k s))
    rintro ⟨Y, d⟩ _
    rw [EliminationOption.numerators, dite_eq_left hr.1]
    apply eraseBindId
    · apply eraseFill _
        (fun i => EliminationOption.read Y (i % rows.size) (rows.size + i / rows.size))
      intro i _
      apply eraseThen (by simpa using eraseInstr 4 (some (i / rows.size, i % rows.size)) id)
      apply eraseThen (by simpa using eraseInstr 1 (some (rows.size + i / rows.size)) id)
      exact eraseRead Y (i % rows.size) _
    · intro a _
      exact erasePure _ id
  · rw [EliminationOption.proposalGrid, ite_eq_right hr]
    exact eraseNone (eraseCheckFalse hr)

private theorem eraseTrack {b cost : ℕ} (f : Unit → ℤ) :
    Erases (tracked b cost f) Subtype.val (EliminationOption.word b (f ())) := by
  unfold tracked EliminationOption.word
  have h := eraseInstr (cost + 2)
    (if h : (f ()).natAbs ≤ 2 ^ b then
      some (⟨⟨f (), h⟩, rfl⟩ : TrackedWord b (f ())) else none) Subtype.val
  by_cases hw : (f ()).natAbs ≤ 2 ^ b <;> simpa [hw] using h

private theorem eraseTrackedResult {b : ℕ} (cost : ℕ) (f : Unit → ℤ) {z : ℤ}
    (h : f () = z) :
    Erases (do
      let w ← tracked b cost f
      pure (⟨w.val, w.property.trans h⟩ : TrackedWord b z)) Subtype.val
      (EliminationOption.word b (f ())) := by
  have he := eraseBind (r := fun w => some w) (eraseTrack (b := b) (cost := cost) f)
    (h := @Subtype.val (Word b) (fun w => w.val = z))
    (fun w _ => erasePure (⟨w.val, w.property.trans h⟩ : TrackedWord b z) Subtype.val)
  simpa using he

private theorem eraseAdd {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    Erases (addV u v) Subtype.val (EliminationOption.word b (u.val.val + v.val.val)) :=
  eraseTrackedResult 1 (fun _ => u.val.val + v.val.val) (congrArg₂ (· + ·) u.property v.property)

private theorem eraseMul {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    Erases (mulV u v) Subtype.val (EliminationOption.word b (u.val.val * v.val.val)) :=
  eraseTrackedResult 1 (fun _ => u.val.val * v.val.val) (congrArg₂ (· * ·) u.property v.property)

private theorem eraseUnitResult {α β : Type} {p : FuelM α} {q : α → β} {o : Option PUnit}
    (h : Erases p (fun _ => ()) o) :
    Erases (p >>= fun a => pure (q a)) (fun _ => ()) o := by
  have he := eraseBind (r := fun _ => some ()) (h := fun _ => ()) h
    (fun a _ => erasePure (q a) (fun _ => ()))
  cases o <;> simpa using he

private theorem eraseCheckAll (k : ℕ) (P : Fin k → Prop)
    (p : (i : Fin k) → FuelM (PLift (P i))) (o : Fin k → Option PUnit)
    (h : ∀ i, Erases (p i) (fun _ => ()) (o i)) :
    Erases (checkAll k P p) (fun _ => ()) ((List.finRange k).forM o) := by
  induction k with
  | zero => exact erasePure _ _
  | succ k ih =>
    rw [List.finRange_succ]
    change Erases _ _ (forM (0 :: List.map Fin.succ (List.finRange k)) o)
    rw [List.forM_cons, List.forM_map]
    unfold checkAll
    apply eraseThen
    · exact eraseInstrId (k + 4) (some ())
    · apply eraseBind (h 0)
      intro _ _
      apply eraseUnitResult
      exact ih _ _ _ (fun i => h i.succ)

private theorem reverseFoldCons {α β : Type} (xs : List β) (f : β → Option α)
    (a : β) (g : α → α → Option α) (s : α) :
    ((a :: xs).mapM f).bind (fun ys => ys.reverse.foldlM g s) =
      (f a).bind fun w => ((xs.mapM f).bind (fun ys => ys.reverse.foldlM g s)).bind
        (fun v => g v w) := by
  cases ha : f a <;> cases hx : xs.mapM f <;>
    simp [List.mapM_cons, ha, hx]

private theorem eraseDotSum {b : ℕ} (k : ℕ) (z : Fin k → ℤ)
    (p : (i : Fin k) → FuelM (TrackedWord b (z i)))
    (o : Fin k → Option (Word b)) (h : ∀ i, Erases (p i) Subtype.val (o i)) :
    Erases (dotSum k z p) Subtype.val
      (((List.finRange k).mapM o).bind fun ys =>
        ys.reverse.foldlM (fun s w => EliminationOption.word b (w.val + s.val)) (Word.zero b)) := by
  induction k with
  | zero => exact erasePure _ _
  | succ k ih =>
    rw [List.finRange_succ, reverseFoldCons, List.mapM_map]
    unfold dotSum
    apply eraseThen
    · exact eraseInstrId (k + 4) (some ())
    · apply eraseBind (h 0)
      intro a _
      apply eraseBind (ih _ _ _ (fun i => h i.succ))
      intro d _
      have H := eraseBind (r := fun w => some w) (eraseAdd a d)
        (h := @Subtype.val (Word b) (fun w => w.val = ∑ i, z i))
        (fun w _ => erasePure (⟨w.val, by rw [w.property, Fin.sum_univ_succ]⟩ :
          TrackedWord b (∑ i, z i)) Subtype.val)
      simpa using H

private theorem eraseEqual {b : ℕ} {x y : ℤ} (u : TrackedWord b x) (v : TrackedWord b y) :
    Erases (checkEqual u v) (fun _ => ()) (if u.val.val = v.val.val then some () else none) := by
  unfold checkEqual
  split <;> rename_i h
  · exact eraseThen (eraseCheck h) (erasePure _ _)
  · exact eraseNone (eraseCheckFalse h)

private theorem eraseCertificateTerm {m b : ℕ} (G : ZMat m m) (A : BareissRun m b)
    (i j : Fin m) (a : Fin A.plan.r) :
    Erases (do
      let c ← instr 5 (fun _ => some (⟨A.coeff[finProdFinEquiv (i,a)], rfl⟩ :
        TrackedWord b (A.plan.coeff i a)))
      let g ← tracked b 4 (fun _ => G (A.plan.row a) j)
      mulV c g) Subtype.val
      (do
        let g ← EliminationOption.word b (G (A.plan.row a) j)
        EliminationOption.word b (A.plan.coeff i a * g.val)) := by
  apply eraseThen
  · exact eraseInstrId 5 (some (⟨A.coeff[finProdFinEquiv (i,a)], rfl⟩ :
      TrackedWord b (A.plan.coeff i a)))
  · apply eraseBind (eraseTrack _)
    intro g _
    exact eraseMul _ g

private theorem eraseCertificateCell {m b : ℕ} (G : ZMat m m) (A : BareissRun m b)
    (i j : Fin m) :
    Erases (do
      let den ← instr 1 (fun _ => some (⟨A.den, rfl⟩ : TrackedWord b A.plan.den))
      let gij ← tracked b 3 (fun _ => G i j)
      let left ← mulV den gij
      let right ← dotSum A.plan.r (fun a => A.plan.coeff i a * G (A.plan.row a) j)
        (fun a => do
          let c ← instr 5 (fun _ => some (⟨A.coeff[finProdFinEquiv (i,a)], rfl⟩ :
            TrackedWord b (A.plan.coeff i a)))
          let g ← tracked b 4 (fun _ => G (A.plan.row a) j)
          mulV c g)
      checkEqual left right) (fun _ => ())
      (EliminationOption.certificateCell (b := b) G A.plan i j) := by
  unfold EliminationOption.certificateCell
  apply eraseThen
  · exact eraseInstrId 1 (some (⟨A.den, rfl⟩ : TrackedWord b A.plan.den))
  · apply eraseBind (eraseTrack _)
    intro gij _
    apply eraseBind (eraseMul _ gij)
    intro left _
    let term (a : Fin A.plan.r) : Option (Word b) :=
      (EliminationOption.word b (G (A.plan.row a) j)).bind fun g =>
        EliminationOption.word b (A.plan.coeff i a * g.val)
    change Erases _ _ (((List.finRange A.plan.r).mapM term).bind fun terms =>
      (terms.reverse.foldlM (fun s w => EliminationOption.word b (w.val + s.val))
        (Word.zero b)).bind fun right => if left.val.val = right.val then some () else none)
    rw [← Option.bind_assoc]
    apply eraseBind (eraseDotSum _ _ _ _ (eraseCertificateTerm G A i j))
    intro right _
    exact eraseEqual left right

private theorem eraseDistinct {m : ℕ} (P : Plan m) (i j : Fin P.r) :
    Erases (instr 7 (fun _ => if h : P.row i = P.row j → i = j then
      some (PLift.up h) else none)) (fun _ => ())
      (if P.row i = P.row j ∧ i ≠ j then none else some ()) := by
  have h := eraseInstr 7 (if h : P.row i = P.row j → i = j then
    some (PLift.up h) else none) (fun _ => ())
  by_cases hij : P.row i = P.row j <;> by_cases he : i = j <;> simpa [hij, he] using h

private def certificateChecks {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    Option PUnit :=
  let P := A.plan
  if 0 < P.den ∧ P.r ≤ n then do
    (List.finRange P.r).forM fun i =>
      (List.finRange P.r).forM fun j =>
        if P.row i = P.row j ∧ i ≠ j then none else some ()
    (List.finRange m).forM fun i =>
      (List.finRange m).forM fun j => EliminationOption.certificateCell (b := b) G P i j
  else none

private theorem eraseCertificateChecks {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    Erases (certify n G A) (fun _ => ()) (certificateChecks n G A) := by
  unfold certify certificateChecks
  dsimp only
  by_cases hd : 0 < A.plan.den
  · apply eraseThen (eraseCheck hd)
    by_cases hr : A.plan.r ≤ n
    · rw [ite_eq_left (And.intro hd hr)]
      apply eraseThen (eraseCheck hr)
      apply eraseBind
        (eraseCheckAll _ _ _ _ fun i => eraseCheckAll _ _ _ _ (eraseDistinct A.plan i))
      intro _ _
      apply eraseUnitResult
      exact eraseCheckAll _ _ _ _ fun i => eraseCheckAll _ _ _ _ (eraseCertificateCell G A i)
    · rw [ite_eq_right (fun h => hr h.2)]
      exact eraseNone (eraseCheckFalse hr)
  · rw [ite_eq_right (fun h => hd h.1)]
    exact eraseNone (eraseCheckFalse hd)

private theorem eraseCertificate {m b : ℕ} (n : ℕ) (G : ZMat m m) (A : BareissRun m b) :
    Erases (do
      let h ← certify n G A
      pure (⟨A, h.down⟩ : {a : BareissRun m b // a.plan.Certified n G}))
      (fun a => a.val.plan) (EliminationOption.certificate n G A) := by
  suffices E : EliminationOption.certificate n G A =
      (certificateChecks n G A).bind (fun _ => some A.plan) by
    rw [E]
    apply eraseBind (eraseCertificateChecks n G A)
    intro h _
    exact erasePure (⟨A, h.down⟩ : {a : BareissRun m b // a.plan.Certified n G}) _
  unfold EliminationOption.certificate certificateChecks
  dsimp only
  split <;> rename_i h
  · have hf : ¬ (0 < A.plan.den ∧ A.plan.r ≤ n) := by
      intro hp
      simp [hp] at h
    simp [hf]
  · have ht : 0 < A.plan.den ∧ A.plan.r ≤ n := by simpa using h
    rw [ite_eq_left ht]
    simp only [bind, Option.bind_assoc]
    rfl

private theorem eraseProposeAndCertify (x : Instance) :
    Erases (proposeAndCertify x.bc x.n x.G) (fun a => a.val.plan) (optionElimination x).run := by
  unfold proposeAndCertify OptionElimination.run optionElimination
  have H := eraseBindId (r := EliminationOption.certificate x.n x.G)
    (eraseProposal x.bc x.n x.G) (fun A _ => eraseCertificate x.n x.G A)
  simpa [bind, Option.bind_assoc] using H

/-- `optionElimination` and the metered `Elimination.proposeAndCertify` return the same
optional pivot plan for every fuel amount at least `Elimination.quota`. -/
theorem fuelErasure (x : Instance) : FuelErasureContract x (optionElimination x) := by
  apply fuelErasure_of_quota
  obtain ⟨u, v, hv, hrun⟩ := eraseProposeAndCertify x
  let q := quota x.t x.n x.b
  have hs := (proposeAndCertify_hasCost x.n x.b x.bc x.G).stable (max u q) (le_max_right ..)
  have he := (hrun (max u q) (le_max_left ..)).1
  change (optionElimination x).run = (certifiedPlanAtBits x.n x.b x.G).plan
  rw [certifiedPlanAtBits_plan, runWithFuel_eq, ← hs.1, he, hv]

end HadamardCount.Listing.Machine
