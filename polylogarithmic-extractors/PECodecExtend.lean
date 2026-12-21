module

public import PECodecSalt

public section
noncomputable section

/-! # A root bound for two distinct pairs of padded strings -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j n : ℕ}

open Polynomial

@[expose] def coeffs (L R : Piece n j) : Polynomial (K j) :=
  C L.2 + C R.2 * X^1 + data j (Fin.append L.1 R.1) * X^2

theorem injective {L R U V : Piece n j} (h : coeffs L R = coeffs U V) :
    L = U ∧ R = V := by
  have c (i : ℕ) := congrArg (fun p : Polynomial (K j) => p.coeff i) h
  have a : L.2 = U.2 := by
    simpa [coeffs,coeff_mul_X_pow'] using c 0
  have b : R.2 = V.2 := by
    simpa [coeffs,coeff_mul_X_pow'] using c 1
  have d : data j (Fin.append L.1 R.1) = data j (Fin.append U.1 V.1) := by
    ext i
    have g := c (i+2)
    simp only [coeffs,coeff_add,coeff_mul_X_pow,a,b,add_right_inj] at g
    exact g
  obtain ⟨u,v⟩ := Net.joined (data_inj _ _ d)
  exact ⟨Prod.ext u a,Prod.ext v b⟩

theorem degree (L R : Piece n j) : (coeffs L R).natDegree ≤ 2*n+1 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · simp
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have d : (data j (Fin.append L.1 R.1)).natDegree ≤ 2*n-1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by omega)
  by_cases hn : n = 0
  · subst n
    simp [data]
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X_pow]
  omega

theorem hits {L R U V : Piece n j} (h : ¬ (L = U ∧ R = V)) :
    (univ.filter fun c => eval L R c = eval U V c).card ≤ 2*n+1 := by
  have ne : coeffs L R - coeffs U V ≠ 0 := sub_ne_zero.mpr fun e => h (injective e)
  refine le_trans (card_le_degree_of_subset_roots (p := coeffs L R - coeffs U V) ?_)
    ((natDegree_sub_le _ _).trans (max_le (degree _ _) (degree _ _)))
  intro c hc
  rw [mem_roots ne,IsRoot.def,eval_sub,sub_eq_zero]
  simpa only [coeffs,eval_add,eval_C,eval_mul,eval_pow,eval_X,pow_one,data_eval,Salt.eval] using
    (show eval L R c = eval U V c from (mem_filter.mp hc).2)

end Salt

end PolylogExtractors.SplitState

end

/-! ## The two local contributions to each field evaluation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j n : ℕ}

@[expose] def lhs (L : Piece n j) (c : K j) :=
  L.2 + point (Fin.append L.1 (0 : Word n)) c * c^2

@[expose] def rhs (R : Piece n j) (c : K j) :=
  R.2 * c + point (Fin.append (0 : Word n) R.1) c * c^2

theorem parts (L R : Piece n j) (c : K j) : eval L R c = lhs L c + rhs R c := by
  have t : Fin.append L.1 R.1 = Fin.append L.1 (0 : Word n) + Fin.append (0 : Word n) R.1 := by
    rw [← Net.plus,add_zero,zero_add]
  rw [eval,t,point_add,add_mul,lhs,rhs]
  abel

theorem from_parts (L R : Piece n j) (w : Draw j) :
    read L R w = w.2.1 + nz w.2.2 * (lhs L (nz w.1) + rhs R (nz w.1)) :=
  by rw [read,parts]

end Salt

end PolylogExtractors.SplitState

end

/-! ## Apply the same column elimination to one more vector -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {n m j : ℕ} {A : Word n → Word m}

@[expose] def update (hn : 0 < n) (A : Word n → Word m) (i : Fin m) (y : Word m) :=
  y + y i • pivot hn (stage hn A i.val) i

@[expose] def run (hn : 0 < n) (A : Word n → Word m) (y : Word m) : ℕ → Word m
  | 0 => y
  | i+1 => if h : i < m then update hn A ⟨i,h⟩ (run hn A y i) else run hn A y i

theorem next (hn : 0 < n) (A : Word n → Word m) (y : Word m) (i : Fin m) :
    run hn A y (i.val+1) = update hn A i (run hn A y i.val) := by
  rw [run,dite_eq_left i.isLt]

theorem on_input (hn : 0 < n) (A : Word n → Word m) (x : Word n) (j : ℕ) :
    run hn A (A x) j = stage hn A j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,stage,ih]
    split <;> rfl

theorem fixed (hn : 0 < n) (A : Word n → Word m) (y : Word m) (b : blank j y) :
    run hn A y j = y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,ih (fun i h => b i (by omega))]
    split
    · next e => rw [update,b ⟨j,e⟩ (by simp),zero_smul,add_zero]
    rfl

theorem carry (hn : 0 < n) (h : ∀ x y, A (x+y) = A x + A y) (y : Word m) (j : ℕ) :
    ∃ z, run hn A y j = y + A z := by
  induction j with
  | zero => exact ⟨0,by rw [run,zero_image h,add_zero]⟩
  | succ j ih =>
    obtain ⟨z,e⟩ := ih
    rw [run]
    split
    · next t =>
      let i : Fin m := ⟨j,t⟩
      obtain ⟨w,r⟩ := in_range hn h i.val (axis (column hn (stage hn A i.val) i))
      rw [update]
      rcases Bit.cases (run hn A y j i) with a|a
      · exact ⟨z,by rw [a,zero_smul,add_zero,e]⟩
      exact ⟨z+w,by rw [a,one_smul,e,h,r,add_assoc]; rfl⟩
    exact ⟨z,e⟩

end Solve

end PolylogExtractors.SplitState

end

/-! ## A full-rank prefix is cleared by forward elimination -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {n m j : ℕ} {A : Word n → Word m}

/-- Every position to be cleared admits a column combination with
a leading one at that position. -/
@[expose] def Leading (A : Word n → Word m) (j : ℕ) :=
  ∀ i : Fin m, i.val < j → ∃ x, blank i.val (A x) ∧ A x i = 1

theorem cleared (hn : 0 < n) (h : ∀ x y, A (x+y) = A x + A y)
    (u : Leading A j) (y : Word m) : blank j (run hn A y j) := by
  induction j generalizing y with
  | zero => intro i hi; omega
  | succ j ih =>
    have r (z) := ih (fun i b => u i (by omega)) z
    intro l b
    rw [run]
    split
    · next t =>
      let i : Fin m := ⟨j,t⟩
      obtain ⟨x,a,v⟩ := u i (by simp [i])
      have c : stage hn A j x i = 1 := by
        rw [← on_input,fixed hn A _ a]
        exact v
      have f := chosen hn (additive hn h j) c
      rw [update,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with d | d
      · have z : pivot hn (stage hn A j) i l = 0 := by
          unfold pivot
          rw [← on_input]
          exact r _ l d
        rw [r y l d,z,mul_zero,zero_add]
      have eq : l = i := Fin.ext d
      subst l
      rw [f,mul_one,ZModModule.add_self]
    exact r y l (by omega)

end Solve

end PolylogExtractors.SplitState

end

/-! ## Right inverses from elimination on the graph of an additive map -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {n m : ℕ} {A : Word n → Word m}

@[expose] def graph (A : Word n → Word m) (x : Word n) := Fin.append (A x) x

theorem leading (s : Function.Surjective A) : Leading (graph A) m := by
  intro i hi
  let t : Fin m := ⟨i.val,hi⟩
  obtain ⟨x,e⟩ := s (axis t)
  refine ⟨x,?_,?_⟩
  · intro j b
    let l : Fin m := ⟨j.val,b.trans hi⟩
    have ne : l ≠ t := fun y => b.ne (congrArg (@Fin.val m) y)
    change Fin.append (A x) x (l.castAdd n) = 0
    rw [Fin.append_left,e,axis,Pi.single_eq_of_ne ne]
  change Fin.append (A x) x (t.castAdd n) = 1
  rw [Fin.append_left,e,axis,Pi.single_eq_same]

@[expose] def preimage (hn : 0 < n) (A : Word n → Word m) (y : Word m) :=
  window n m (run hn (graph A) (Fin.append y (0 : Word n)) m)

theorem section_of (hn : 0 < n) (h : ∀ x y, A (x+y) = A x + A y)
    (s : Function.Surjective A) (y : Word m) :
    A (preimage hn A y) = y := by
  have a (x z) : graph A (x+z) = graph A x + graph A z := by
    rw [graph,h,Net.plus]
    rfl
  obtain ⟨z,e⟩ := carry hn a (Fin.append y (0 : Word n)) m
  have u := cleared hn a (leading s) (Fin.append y (0 : Word n))
  rw [graph,← Net.plus,zero_add] at e
  rw [e] at u
  have t : window n m (Fin.append (y+A z) z) = z := by
    funext j
    exact (Window.get _ (Fin.natAdd m j)).trans (Fin.append_right _ _ _)
  rw [preimage,e,t]
  funext i
  have b := u (i.castAdd n) i.isLt
  rw [Fin.append_left,Pi.add_apply] at b
  exact add_left_cancel (b.trans (ZModModule.add_self _).symm)

end Solve

end PolylogExtractors.SplitState

end

/-! ## One bounded loop for the carried vector -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {I : Type} {r n m t : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n x) → Word (m x)} {y : (x : I) → Word (m x)}

theorem program_update (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (p : Program r v (fun x => packed (L x)))
    (Y : Program r v (fun x => number (y x))) {i : (x : I) → Fin (m x)}
    (j : Small r v (fun x => (i x).val)) :
    Program r v (fun x => number (update (a x) (L x) (i x) (y x))) := by
  have z := program_stage N M a p j (fun x => (i x).isLt.le)
  have g := program_pivot N M a z (i := i) j
  have b := Program.binarySum M Y g
  refine ((Y.bit (i := i) j).branch Y b).agree fun x => ?_
  rw [update]
  rcases Bit.cases (y x (i x)) with e|e <;> simp [e,ZMod.val_one]

theorem program_run (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (p : Program r v (fun x => packed (L x)))
    (Y : Program r v (fun x => number (y x))) (T : Small r v t)
    (h : ∀ x, t x ≤ m x) :
    Program r v (fun x => number (run (a x) (L x) (y x) (t x))) := by
  let st := fun x j => number (run (a x) (L x) (y x) j)
  have b : Program.Space r t st := .width M.b fun _ _ _ => Place.number_bound _
  refine .loop st T.p T.b Y b ?_
  let i : (z : Steps t) → Fin (m z.1) := fun z => ⟨z.2.val,z.2.isLt.trans_le (h z.1)⟩
  have k := program_update (L := fun z : Steps t => L z.1)
    (y := fun z => run (a z.1) (L z.1) (y z.1) z.2.val)
    (N.up t st) (M.up t st) (fun z => a z.1) (p.up t st) (Program.state b) (i := i) (T.step st)
  exact k.agree fun z => congrArg number (next (a z.1) (L z.1) (y z.1) (i z)).symm

end Solve

end PolylogExtractors.SplitState

end

/-! ## Uniform computation of a preimage on every surjective binary map -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {I : Type} {r n m : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n x) → Word (m x)} {y : (x : I) → Word (m x)}

theorem program_preimage (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (p : Program (fun z : Steps n => r z.1) (Program.indexed v n)
      (fun z => number (L z.1 (axis z.2))))
    (Y : Program r v (fun x => number (y x))) :
    Program r v (fun x => number (preimage (a x) (L x) (y x))) := by
  have e : Program (fun z : Steps n => r z.1) (Program.indexed v n)
      (fun z => number (axis z.2)) :=
    Program.oneHot (a := fun z => z.2) (N.ix n) N.index
  have u : Program r v (fun x => packed (graph (L x))) :=
    program_pack N (M.add N) (p.concat e (M.ix n))
  have zero : Program r v (fun x => number (0 : Word (n x))) :=
    (Program.const 0).agree fun x => by simp [number]
  have t := Y.concat zero M
  exact (program_run N (M.add N) a u t M (fun _ => Nat.le_add_right _ _)).extract N M

end Solve

end PolylogExtractors.SplitState

end

/-! ## Extending a surjective binary map by one coordinate -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
variable {n m : ℕ} {A : Word n → Word m}

@[expose] def row (A : Word n → Word m) (i : ℕ) (x : Word n) : Word (m+1) :=
  Fin.append (A x) (fun _ => digit x i : Word 1)

theorem row_add (h : ∀ x y, A (x+y) = A x + A y)
    (i : ℕ) (x y : Word n) : row A i (x+y) = row A i x + row A i y := by
  simp only [row,h,Pivot.read_add]
  exact Net.plus _ _ _ _

theorem more (h : ∀ x y, A (x+y) = A x + A y) (s : Function.Surjective A)
    (t : m < n) : ∃ i < n, Function.Surjective (row A i) := by
  have c : ¬Function.Injective A := by
    intro p
    have f := Fintype.card_le_of_injective _ p
    simp only [Word,Fintype.card_fun,Fintype.card_fin,ZMod.card] at f
    exact (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) t).not_ge f
  unfold Function.Injective at c
  push Not at c
  obtain ⟨u,v,e,d⟩ := c
  have z : A (u+v) = 0 := by rw [h,e,ZModModule.add_self]
  have j : ∃ i, u i ≠ v i := Function.ne_iff.mp d
  obtain ⟨i,g⟩ := j
  have a : digit (u+v) i.val = 1 := by
    rw [Window.get,Pi.add_apply]
    exact (Bit.cases _).resolve_left fun r => g (add_right_cancel
      (r.trans (ZModModule.add_self _).symm))
  refine ⟨i.val,i.isLt,?_⟩
  intro y
  obtain ⟨⟨w,b⟩,rfl⟩ := (Fin.appendEquiv m 1).surjective y
  obtain ⟨x,rfl⟩ := s w
  let k := digit x i.val + b 0
  suffices ∃ p, A p = A x ∧ digit p i.val = b 0 by
    obtain ⟨p,t₁,t₂⟩ := this
    use p
    change Fin.append (A p) (fun _ => digit p i.val : Word 1) = Fin.append (A x) b
    rw [t₁,t₂,show (fun _ => b 0) = b from funext fun j => congrArg b (Subsingleton.elim _ _)]
  rcases Bit.cases k with f|f
  · exact ⟨x,rfl,add_right_cancel (f.trans (ZModModule.add_self _).symm)⟩
  refine ⟨x+(u+v),by rw [h,z,add_zero],?_⟩
  rw [Pivot.read_add,a,← f]
  unfold k
  rw [← add_assoc,ZModModule.add_self,zero_add]

end Solve

end PolylogExtractors.SplitState

end
