module

public import PEOrdinaryShare

public section
noncomputable section

/-! # Computing the two embeddings and a linear branch -/

section

open Classical

namespace PolylogExtractors

namespace Disclosure

open Finset Lengths ListCase

variable {n m k l s u : ℕ} {v : ListCase} {a : Bool}

variable {I : Type} {r n' m' s' B : I → ℕ} {o : I → ℕ → ℕ} {b : Mode}

open Compression

theorem ambient_cost (N : Small r o n') (b : Mode) :
    Small r o (fun i => ambient b (n' i)) := by
  cases b
  · exact N.add N
  exact N

theorem first_prog (N : Small r o n') (b : Mode)
    {x : ∀ i, Word (n' i)} (p : Program r o fun i => number (x i)) :
    Program r o (fun i => number (first b (n' i) (x i))) := by
  cases b
  · exact p.concat (y := fun i => (0 : Word (n' i)))
      ((Program.const 0).agree fun i => by simp [number]) N
  exact p

theorem last_prog (N : Small r o n') (b : Mode)
    {x : ∀ i, Word (n' i)} (p : Program r o fun i => number (x i)) :
    Program r o (fun i => number (last b (n' i) (x i))) := by
  cases b
  · have z : Program r o (fun i => number (0 : Word (n' i))) :=
      (Program.const 0).agree fun i => by simp [number]
    exact z.concat p N
  exact p

theorem fallback_prog (N : Small r o n') (M : Small r o m') (b : Mode)
    {x : ∀ i, Word (ambient b (n' i))} (p : Program r o fun i => number (x i)) :
    Program r o (fun i => number (fallback b (n' i) (m' i) (x i))) := by
  cases b
  · exact Program.binarySum M (p.extract M (.const 0)) (p.extract M N)
  exact p.extract M (.const 0)

end Disclosure
end PolylogExtractors

end

/-! ## A rank test by deterministic column elimination -/

section

open Classical

namespace PolylogExtractors

namespace Echelon

open Finset

variable {n m k d : ℕ} {A : Word n → Word m}

/-- A coordinate vector over the binary field. -/
abbrev axis (i : Fin n) : Word n := Pi.single i 1

theorem zero_image (h : ∀ x y, A (x+y) = A x + A y) : A 0 = 0 := by
  have w := h 0 0
  rw [zero_add] at w
  exact add_left_cancel (w.symm.trans (add_zero _).symm)

theorem at_axis (h : ∀ x y, A (x+y) = A x + A y) (i : Fin m)
    (x : Word n) (e : A x i = 1) : ∃ j, A (axis j) i = 1 := by
  let f : Word n →+ Word m := ⟨⟨A,zero_image h⟩,h⟩
  have a : (∑ j, Pi.single j (x j)) = x := by
    funext j
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  by_contra! t
  change f x i = 1 at e
  rw [← a,map_sum,Finset.sum_apply] at e
  have g (j : Fin n) : f (Pi.single j (x j)) i = 0 := by
    rcases Bit.cases (x j) with b|b
    · rw [b,Pi.single_zero,map_zero]
      rfl
    rw [b]
    exact (Bit.cases (A (axis j) i)).resolve_right (t j)
  simp [g] at e

/-- Natural-number test used by the bounded scan. -/
@[expose] def rejects (A : Word n → Word m) (i : Fin m) (j : ℕ) : ℕ :=
  if h : j < n then 1 - (A (axis ⟨j,h⟩) i).val else 1

/-- Select the last available pivot, with a fixed fallback. -/
@[expose] def column (hn : 0 < n) (A : Word n → Word m) (i : Fin m) : Fin n :=
  ⟨Place.pick (rejects A i) n,Place.pick_lt _ hn⟩

/-- Column selected for the current elimination step. -/
@[expose] def pivot (hn : 0 < n) (A : Word n → Word m) (i : Fin m) :=
  A (axis (column hn A i))

theorem chosen (hn : 0 < n) (h : ∀ x y, A (x+y) = A x + A y) {i : Fin m}
    {x : Word n} (b : A x i = 1) : pivot hn A i i = 1 := by
  have c : ∃ j < n, rejects A i j = 0 := by
    obtain ⟨j,e⟩ := at_axis h i x b
    exact ⟨j.val,j.isLt,by simp [rejects,e,ZMod.val_one]⟩
  have w := Place.accepts c
  rw [rejects,dite_eq_left (Place.pick_lt _ hn)] at w
  rcases Bit.cases (pivot hn A i i) with k|k
  · change 1-(pivot hn A i i).val = 0 at w
    simp [k] at w
  exact k
end Echelon
end PolylogExtractors

end

/-! ## The pivot test is exact on binary additive maps -/

section

open Classical

namespace PolylogExtractors

namespace Echelon

open Finset

variable {n m k d : ℕ} {A : Word n → Word m}

/-- Eliminate a coordinate using a column from the current image. -/
@[expose] def nextMap (hn : 0 < n) (A : Word n → Word m) (i : Fin m) (x : Word n) :=
  A x + (A x i) • pivot hn A i

/-- Matrix after a prescribed number of pivot steps. -/
@[expose] def stage (hn : 0 < n) (A : Word n → Word m) : ℕ → Word n → Word m
  | 0 => A
  | j+1 => if b : j < m then nextMap hn (stage hn A j) ⟨j,b⟩ else stage hn A j

/-- Every elimination step finds a nonzero entry in the required position. -/
@[expose] def passes (hn : 0 < n) (A : Word n → Word m) :=
  ∀ i : Fin m, pivot hn (stage hn A i.val) i i = 1

theorem next_stage (hn : 0 < n) (A : Word n → Word m) (i : Fin m) :
    stage hn A (i.val+1) = nextMap hn (stage hn A i.val) i := by
  rw [stage,dite_eq_left i.isLt]

theorem additive (hn : 0 < n) (h : ∀ x y, A (x+y) = A x+A y)
    (k : ℕ) (x y : Word n) :
    stage hn A k (x+y) = stage hn A k x + stage hn A k y := by
  induction k with
  | zero => exact h x y
  | succ k ih =>
    rw [stage]
    split
    · simp only [nextMap,ih,Pi.add_apply,add_smul]
      abel
    exact ih

/-- All columns through step j have zero entries in the first j positions. -/
@[expose] def blank (j : ℕ) (y : Word m) := ∀ i : Fin m, i.val < j → y i = 0

theorem triangular (hn : 0 < n) (p : passes hn A) (j : ℕ) (x : Word n) :
    blank j (stage hn A j x) := by
  induction j generalizing x with
  | zero => intro i e; omega
  | succ j ih =>
    intro i e
    rw [stage]
    split
    · next b =>
      let k : Fin m := ⟨j,b⟩
      rw [nextMap,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with r|r
      · rw [ih x i r,show pivot hn (stage hn A j) k i = 0 from ih _ i r]
        simp
      have z : i = k := Fin.ext r
      subst i
      rw [p k,mul_one,CharTwo.add_self_eq_zero]
    exact ih x i (by omega)

theorem covers (hn : 0 < n) (s : Function.Surjective A) (j : ℕ)
    (y : Word m) (e : blank j y) : ∃ x, stage hn A j x = y := by
  induction j with
  | zero => exact s y
  | succ j ih =>
    obtain ⟨x,b⟩ := ih (fun i g => e i (by omega))
    use x
    rw [stage]
    split
    · next t =>
      rw [nextMap,b,e ⟨j,t⟩ (by simp),zero_smul,add_zero]
    exact b

theorem in_range (hn : 0 < n) (h : ∀ x y, A (x+y) = A x+A y)
    (j : ℕ) (x : Word n) : ∃ z, A z = stage hn A j x := by
  induction j generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ j ih =>
    rw [stage]
    split
    · next b =>
      obtain ⟨z,a⟩ := ih x
      obtain ⟨u,c⟩ := ih (axis (column hn (stage hn A j) ⟨j,b⟩))
      unfold nextMap
      rcases Bit.cases (stage hn A j x ⟨j,b⟩) with t|t
      · rw [t,zero_smul,add_zero]
        exact ⟨z,a⟩
      rw [t,one_smul]
      exact ⟨z+u,by rw [h,a,c]; rfl⟩
    exact ih _

theorem criterion (hn : 0 < n) (h : ∀ x y, A (x+y) = A x+A y) :
    passes hn A ↔ Function.Surjective A := by
  constructor
  · intro p y
    suffices ∀ j ≤ m, ∀ y : Word m, blank j y → ∃ z, A z = y from
      this 0 (by omega) y (by intro i t; omega)
    intro j b w t
    induction b using Nat.decreasingInduction generalizing w with
    | self =>
      refine ⟨0,(zero_image h).trans ?_⟩
      exact funext fun i => (t i i.isLt).symm
    | of_succ j b ih =>
      let i : Fin m := ⟨j,b⟩
      let c := pivot hn (stage hn A j) i
      have g : c i = 1 := p i
      have r : blank j c := triangular hn p j _
      obtain ⟨z,u⟩ := in_range hn h j (axis (column hn (stage hn A j) i))
      change A z = c at u
      rcases Bit.cases (w i) with f|f
      · apply ih w
        intro l l'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l') with k|k
        · exact t l k
        rw [show l = i from Fin.ext k,f]
      have a : blank (j+1) (w+c) := by
        intro l l'
        rw [Pi.add_apply]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l') with k|k
        · rw [t l k,r l k,zero_add]
        rw [show l = i from Fin.ext k,f,g,CharTwo.add_self_eq_zero]
      obtain ⟨x,k⟩ := ih _ a
      refine ⟨x+z,?_⟩
      rw [h,k,u,add_assoc]
      have l : c+c = 0 := funext fun _ => CharTwo.add_self_eq_zero _
      rw [l,add_zero]
  intro s i
  obtain ⟨x,g⟩ := covers hn s i.val (axis i) (by
    intro j e
    simp [axis,show j ≠ i from fun k => by subst j; omega])
  exact chosen hn (additive hn h _) (x := x) (by rw [g,axis,Pi.single_eq_same])
end Echelon
end PolylogExtractors

end

/-! ## Reading and updating one packed matrix in the program model -/

section

open Classical

namespace PolylogExtractors

namespace Echelon

open Finset

variable {n m k d : ℕ} {A : Word n → Word m}

/-- Consecutive columns in a single register. -/
@[expose] def packed (A : Word n → Word m) :=
  Place.pack (2^m) (Place.extend fun i => number (A (axis i))) n

theorem packed_bound (A : Word n → Word m) : packed A < 2^(m*n) := by
  rw [pow_mul]
  exact Place.bound fun i hi => by
    rw [Place.extend,dite_eq_left hi]
    exact Place.number_bound _

theorem packed_read (A : Word n → Word m) (i : Fin n) :
    Place.get (2^m) (packed A) i.val = number (A (axis i)) := by
  have h : ∀ j < n, (Place.extend fun i => number (A (axis i))) j < 2^m := by
    intro j l
    rw [Place.extend,dite_eq_left l]
    exact Place.number_bound _
  rw [packed,Place.read h i.isLt,Place.extend,dite_eq_left i.isLt]

variable {I : Type} {r n' m' t : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n' x) → Word (m' x)}

theorem program_pack (N : Small r v n') (M : Small r v m')
    (p : Program (fun z : Steps n' => r z.1) (Program.indexed v n') fun z =>
      number (L z.1 (axis z.2))) :
    Program r v (fun x => packed (L x)) := by
  apply Program.rangeSum N
  refine ((M.shift.ix _ |>.exp N.index).mul p).agree fun z => ?_
  rw [Place.extend,dite_eq_left z.2.isLt]

theorem program_get (M : Small r v m') (p : Program r v (fun x => packed (L x)))
    {i : ∀ x, Fin (n' x)} (j : Small r v (fun x => (i x).val)) :
    Program r v (fun x => number (L x (axis (i x)))) :=
  (p.digit M.shift j).agree fun _ => packed_read _ _

theorem program_pivot (N : Small r v n') (M : Small r v m') (a : ∀ x, 0 < n' x)
    (p : Program r v (fun x => packed (L x)))
    {i : ∀ x, Fin (m' x)} (j : Small r v (fun x => (i x).val)) :
    Program r v (fun x => number (pivot (a x) (L x) (i x))) := by
  have k := program_get (L := fun z : Steps n' => L z.1)
    (M.ix n') (p.ix n') (i := fun z => z.2) N.index
  have g := k.bit (i := fun z => i z.1) (j.ix n')
  have e := Program.scan N (ok := fun x => rejects (L x) (i x))
    (((Program.const 1).sub g).agree fun z => by rw [rejects,dite_eq_left z.2.isLt])
  exact program_get M p (i := fun x => column (a x) (L x) (i x)) e

theorem program_next (N : Small r v n') (M : Small r v m') (a : ∀ x, 0 < n' x)
    (p : Program r v (fun x => packed (L x)))
    {i : ∀ x, Fin (m' x)} (j : Small r v (fun x => (i x).val)) :
    Program r v (fun x => packed (nextMap (a x) (L x) (i x))) := by
  have c := program_pivot N M a p (i := i) j
  apply program_pack N M
  have k := program_get (L := fun z : Steps n' => L z.1)
    (M.ix n') (p.ix n') (i := fun z => z.2) N.index
  have g := k.bit (i := fun z => i z.1) (j.ix n')
  have b := Program.binarySum (M.ix n') k (c.ix n')
  refine (g.branch k b).agree fun z => ?_
  rw [nextMap]
  rcases Bit.cases (L z.1 (axis z.2) (i z.1)) with t|t <;> simp [t,ZMod.val_one]
end Echelon
end PolylogExtractors

end

/-! ## Testing surjectivity within a uniform polynomial bound -/

section

open Classical

namespace PolylogExtractors

namespace Echelon

open Finset

variable {n m k d : ℕ} {A : Word n → Word m}

variable {I : Type} {r n' m' t : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n' x) → Word (m' x)}

theorem program_stage (N : Small r v n') (M : Small r v m') (a : ∀ x, 0 < n' x)
    (p : Program r v (fun x => packed (L x))) (T : Small r v t)
    (h : ∀ x, t x ≤ m' x) :
    Program r v (fun x => packed (stage (a x) (L x) (t x))) := by
  let st := fun x k => packed (stage (a x) (L x) k)
  have b : Program.Space r t st := .width (M.mul N).b fun _ _ _ => packed_bound _
  refine .loop st T.p T.b p b ?_
  let i : (z : Steps t) → Fin (m' z.1) := fun z => ⟨z.2.val,z.2.isLt.trans_le (h z.1)⟩
  have k := program_next (L := fun z : Steps t => stage (a z.1) (L z.1) z.2.val)
    (N.up t st) (M.up t st) (fun z => a z.1) (Program.state b) (i := i) (T.step st)
  exact k.agree fun z => congrArg packed (next_stage (a z.1) (L z.1) (i z)).symm

theorem program_rank (N : Small r v n') (M : Small r v m') (a : ∀ x, 0 < n' x)
    (add : ∀ x u w, L x (u+w) = L x u + L x w)
    (p : Program (fun z : Steps n' => r z.1) (Program.indexed v n') fun z =>
      number (L z.1 (axis z.2))) :
    Program r v (fun x => Program.truth (Function.Surjective (L x))) := by
  have g := program_pack N M p
  have b := program_stage (L := fun z : Steps m' => L z.1) (N.ix m') (M.ix m')
    (fun z => a z.1) (g.ix m') M.index (fun z => z.2.isLt.le)
  have k := program_pivot (L := fun z : Steps m' => stage (a z.1) (L z.1) z.2.val)
    (N.ix m') (M.ix m') (fun z => a z.1) b (i := fun z => z.2) M.index
  have e := k.bit (i := fun z => z.2) M.index
  have f : Program r v (fun x => Program.truth (passes (a x) (L x))) := by
    apply Program.forallTest M
    refine e.agree fun z => ?_
    rcases Bit.cases (pivot (a z.1) (stage (a z.1) (L z.1) z.2.val) z.2 z.2) with t|t <;>
      simp [Program.truth,t,ZMod.val_one]
  exact f.agree fun x => congrArg Program.truth (propext (criterion (a x) (add x)))
end Echelon
end PolylogExtractors

end
