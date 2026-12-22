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

/-- Polynomial encoding the two pads as lowest coefficients, followed by both data words. -/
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

/-- Left pad and left data contribution to the polynomial evaluated at c. -/
@[expose] def lhs (L : Piece n j) (c : K j) :=
  L.2 + point (Fin.append L.1 (0 : Word n)) c * c^2

/-- Right pad times c and right data contribution to the evaluation. -/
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

/-- Add the current pivot column when coordinate i of the target is set. -/
@[expose] def update (hn : 0 < n) (A : Word n → Word m) (i : Fin m) (y : Word m) :=
  y + y i • pivot hn (stage hn A i.val) i

/-- Apply successive column elimination steps to the target, stopping after m coordinates. -/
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

/-- Append x to its image so elimination tracks the input coefficients. -/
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

/-- Graph elimination produces a preimage of y when A is additive and onto. -/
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

/-! ## Computing preimages under surjective binary linear maps -/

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

/-! ## Extending a surjective binary linear map by one coordinate -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
variable {n m : ℕ} {A : Word n → Word m}

/-- Append input coordinate i to the output, using zero beyond the input length. -/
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

/-! # A square extension keeping the original output as the initial block -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
variable {n m : ℕ} {A : Word n → Word m}

/-- Return zero precisely when appending coordinate i gives a surjection. -/
@[expose] def test (A : Word n → Word m) (i : ℕ) :=
  if Function.Surjective (row A i) then 0 else 1

/-- Repeatedly append the last coordinate preserving surjectivity, defaulting to coordinate zero. -/
@[expose] def grow (A : Word n → Word m) : (j : ℕ) → Word n → Word (m+j)
  | 0 => A
  | j+1 => row (grow A j) (Place.pick (test (grow A j)) n)

theorem grow_add (h : ∀ x y, A (x+y) = A x + A y) (j : ℕ) :
    ∀ x y, grow A j (x+y) = grow A j x + grow A j y := by
  induction j with
  | zero => exact h
  | succ j ih => exact row_add ih _

theorem grow_onto (h : ∀ x y, A (x+y) = A x + A y) (s : Function.Surjective A)
    (j : ℕ) (r : m+j ≤ n) : Function.Surjective (grow A j) := by
  induction j with
  | zero => exact s
  | succ j ih =>
    obtain ⟨i,t,d⟩ := more (grow_add h j) (ih (by omega)) (by omega)
    have z := Place.accepts (ok := test (grow A j)) (r := n)
      ⟨i,t,by rw [test,ite_eq_left d]⟩
    by_contra b
    rw [grow] at b
    rw [test,ite_eq_right b] at z
    contradiction

theorem grow_front (A : Word n → Word m) (j : ℕ) (x : Word n) :
    window m 0 (grow A j x) = A x := by
  induction j with
  | zero =>
    funext i
    exact (congrArg (digit (A x)) (zero_add i.val)).trans (Window.get (A x) i)
  | succ j ih =>
    funext i
    have l : i.val < m+j := by omega
    rw [← ih]
    simp only [grow,row,window,zero_add,digit,dite_eq_left l,
      dite_eq_left (show i.val < m+(j+1) by omega)]
    exact Fin.append_left (n := 1) (grow A j x) _ (⟨i.val,l⟩ : Fin (m+j))

end Solve

end PolylogExtractors.SplitState

end

/-! ## Free coordinates for every linear fibre -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
variable {n m : ℕ} {A : Word n → Word m}

/-- Use the added coordinates as free bits and solve the completed system. -/
@[expose] def fill (hn : 0 < n) (A : Word n → Word m) (y : Word m)
    (r : Word (n-m)) := preimage hn (grow A (n-m)) (Fin.append y r)

theorem ordered (hn : 0 < n) (hm : m ≤ n) (h : ∀ x y, A (x+y) = A x + A y)
    (s : Function.Surjective A) (y : Word m) (r : Word (n-m)) :
    grow A (n-m) (fill hn A y r) = Fin.append y r :=
  section_of hn (grow_add h _) (grow_onto h s _ (by omega)) _

theorem solved (hn : 0 < n) (hm : m ≤ n) (h : ∀ x y, A (x+y) = A x + A y)
    (s : Function.Surjective A) (y : Word m) (r : Word (n-m)) :
    A (fill hn A y r) = y := by
  rw [← grow_front A (n-m),ordered hn hm h s,Lengths.appended]

theorem bijective (hn : 0 < n) (hm : m ≤ n) (h : ∀ x y, A (x+y) = A x + A y)
    (s : Function.Surjective A) :
    Function.Bijective (fun z : Word m × Word (n-m) => fill hn A z.1 z.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,p⟩ ⟨y,q⟩ e
    have t := congrArg (grow A (n-m)) e
    simp only [ordered hn hm h s] at t
    exact Prod.ext (Net.joined t).1 (Net.joined t).2
  rw [Fintype.card_prod,TV.card,TV.card,TV.card,← pow_add,Nat.add_sub_of_le hm]

end Solve

end PolylogExtractors.SplitState

end

/-! ## Uniform rank search for the next free coordinate -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {I : Type} {r n m i : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n x) → Word (m x)} {y : (x : I) → Word (m x)}

theorem row_program (N : Small r v n) (M : Small r v m)
    (p : Program r v (fun x => packed (L x))) (u : Small r v i) :
    Program (fun z : Steps n => r z.1) (Program.indexed v n)
      (fun z => number (row (L z.1) (i z.1) (axis z.2))) := by
  have t := program_get (L := fun z : Steps n => L z.1) (M.ix n) (p.ix n)
    (i := fun z => z.2) N.index
  have f : Program (fun z : Steps n => r z.1) (Program.indexed v n)
      (fun z => number (fun _ => digit (axis z.2) (i z.1) : Word 1)) := by
    apply Program.bits (.const 1)
    exact ((Program.oneHot (a := fun z => z.2) (N.ix n) N.index).atBit (u.ix n)).ix _
  exact t.concat f (M.ix n)

theorem scan_program (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (h : ∀ x u w, L x (u+w) = L x u + L x w)
    (p : Program r v (fun x => packed (L x))) :
    Small r v (fun x => Place.pick (test (L x)) (n x)) := by
  apply Program.scan N
  have t := program_rank (L := fun z : Steps n => row (L z.1) z.2.val)
    (N.ix n) ((M.ix n).add (.const 1)) (fun z => a z.1)
    (fun z => row_add (h z.1) _) (row_program (N.ix n) (M.ix n) (p.ix n) N.index)
  refine (t.branch (.const 1) (.const 0)).agree fun z => ?_
  by_cases e : Function.Surjective (row (L z.1) z.2.val) <;> simp [Program.truth,test,e]

end Solve

end PolylogExtractors.SplitState

end

/-! ## An explicit bijective encoding of a linear fibre -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
open Echelon
variable {I : Type} {r n m t : I → ℕ} {v : I → ℕ → ℕ}
  {L : (x : I) → Word (n x) → Word (m x)} {y : (x : I) → Word (m x)}

theorem program_grow (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (h : ∀ x u w, L x (u+w) = L x u + L x w)
    (p : Program r v (fun x => packed (L x))) (T : Small r v t) :
    Program r v (fun x => packed (grow (L x) (t x))) := by
  let st := fun x j => packed (grow (L x) j)
  have b : Program.Space r t st := by
    refine .width ((M.add T).mul N).b (fun x j e => ?_)
    exact (packed_bound _).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left e _)))
  refine .loop st T.p T.b p b ?_
  let F := fun z : Steps t => grow (L z.1) z.2.val
  have d := N.up t st
  have m' := (M.up t st).add (T.step st)
  have g := scan_program (L := F) d m' (fun z => a z.1)
    (fun z => grow_add (h z.1) _) (Program.state b)
  exact program_pack (L := fun z : Steps t => row (F z) (Place.pick (test (F z)) (n z.1)))
    d (m'.add (.const 1)) (row_program d m' (Program.state b) g)

theorem program_fill (N : Small r v n) (M : Small r v m) (a : ∀ x, 0 < n x)
    (h : ∀ x u w, L x (u+w) = L x u + L x w)
    (p : Program (fun z : Steps n => r z.1) (Program.indexed v n)
      (fun z => number (L z.1 (axis z.2))))
    (Y : Program r v (fun x => number (y x))) {w : (x : I) → Word (n x - m x)}
    (W : Program r v (fun x => number (w x))) :
    Program r v (fun x => number (fill (a x) (L x) (y x) (w x))) := by
  let t := N.sub M
  have u := program_grow N M a h (program_pack N M p) t
  have e := program_get (L := fun z : Steps n => grow (L z.1) (n z.1-m z.1))
    ((M.add t).ix n) (u.ix n) (i := fun z => z.2) N.index
  exact program_preimage N (M.add t) a e (Y.concat W M)

end Solve

end PolylogExtractors.SplitState

end

/-! ## The crossed reads and the permutation check -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

/-- Dimensions for the code before the extra message bits are removed. -/
structure Format where
  /-- Size of the core block used to prescribe a response. -/
  x : ℕ
  /-- Width of the block supplying an index for reading the opposite state. -/
  q : ℕ
  /-- Bit length shared by each pad and the full key. -/
  e : ℕ
  /-- Number of initial key bits used to choose the two indices. -/
  d : ℕ
  /-- Length of the index selecting a linear response map. -/
  r : ℕ
  /-- Internal message length, including any auxiliary message bits. -/
  m : ℕ
  /-- Width of the check tag appended to each response body. -/
  a : ℕ
  head : 0 < x
  fits : m+a ≤ x
  seed : d ≤ e

namespace Format

/-- Total bits in one state, including its two core blocks and pad. -/
@[expose] def n (p : Format) := p.x+p.q+p.e
/-- Width of one full response, comprising body and tag. -/
@[expose] def M (p : Format) := p.m+p.a
/-- The x-bit data block and q-bit index block before padding. -/
abbrev Core (p : Format) := Word p.x × Word p.q
/-- Local core together with its e-bit pad. -/
abbrev State (p : Format) := p.Core × Word p.e
/-- A local answer with m body bits followed by a tag of length a. -/
abbrev Response (p : Format) := Word p.M
/-- Encoding randomness specifying the left state, right block, full key and free coordinates. -/
abbrev Tape (p : Format) := p.State × Word p.q × Word p.e × Word (p.x-p.M)

end Format

/-- The crossed reads and a seed whose full word can be prescribed
by changing only the second pad. -/
structure Machine (p : Format) where
  /-- Full key computed jointly from both padded states. -/
  whole : p.State → p.State → Word p.e
  /-- Reconstruct the right pad for a prescribed full key and fixed right core. -/
  peel : p.State → p.Core → Word p.e → Word p.e
  right : ∀ X y t, whole X (y,peel X y t) = t
  left : ∀ X y B, peel X y (whole X (y,B)) = B
  /-- Use the short key and local block to select the opposite read index. -/
  T : Word p.d → Word p.q → Word p.r
  /-- Indexed linear core measurements, surjective on the first block alone. -/
  H : Word p.r → p.Core → p.Response
  add : ∀ i x y, H i (x+y) = H i x + H i y
  onto : ∀ i, Function.Surjective (fun x => H i (x,0))
  /-- Required sum of the two response tags for a given pair of bodies. -/
  check : Word p.m → Word p.m → Word p.a

namespace Machine
variable {p : Format}

/-- First m bits of a response, used in the message sum. -/
@[expose] def body (P : p.Response) := window p.m 0 P
/-- The trailing tag of length a, checked jointly against the two bodies. -/
@[expose] def tag (P : p.Response) := window p.a p.m P

/-- First d bits of the jointly computed full key. -/
@[expose] def key (B : Machine p) (X Y : p.State) := window p.d 0 (B.whole X Y)

/-- Measure the first core at the index derived from the second state and s. -/
@[expose] def answerAt (B : Machine p) (s : Word p.d) (X Y : p.State) :=
  B.H (B.T s Y.1.2) X.1

/-- Return the sum of the bodies if the tags pass, otherwise reject. -/
@[expose] def test (B : Machine p) (P Q : p.Response) : Option (Word p.m) :=
  if tag P + tag Q = B.check (body P) (body Q) then
    some (body P + body Q) else none

/-- Check the two crossed responses obtained with a prescribed key. -/
@[expose] def decodeAt (B : Machine p) (s : Word p.d) (X Y : p.State) :=
  B.test (B.answerAt s X Y) (B.answerAt s Y X)

/-- Decode using the short key computed from the supplied states. -/
@[expose] def decode (B : Machine p) (X Y : p.State) := B.decodeAt (B.key X Y) X Y

/-- Unique right response paired with P to decode message z. -/
@[expose] def mate (B : Machine p) (z : Word p.m) (P : p.Response) : p.Response :=
  Fin.append (body P + z) (tag P + B.check (body P) (body P+z))

end Machine

end PolylogExtractors.SplitState

end

/-! ## The accepted pairs for one message form a permutation graph -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format}

theorem put (P : p.Response) : Fin.append (body P) (tag P) = P := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv p.m p.a).surjective P
  change Fin.append (window p.m 0 (Fin.append x y)) (window p.a p.m (Fin.append x y)) =
    Fin.append x y
  rw [Lengths.appended,Readout.window_append_right]

theorem parts {P Q : p.Response} (u : body P = body Q) (v : tag P = tag Q) : P = Q :=
  (put P).symm.trans ((congrArg₂ Fin.append u v).trans (put Q))

theorem mate_iff (B : Machine p) (z : Word p.m) (P Q : p.Response) :
    B.test P Q = some z ↔ Q = B.mate z P := by
  have a : body (B.mate z P) = body P + z := Lengths.appended _ _
  have b : tag (B.mate z P) = tag P + B.check (body P) (body P+z) :=
    Readout.window_append_right _ _
  constructor
  · rw [test]
    split
    · next e =>
      intro h
      apply parts
      · rw [a,← Option.some.inj h,← add_assoc,ZModModule.add_self,zero_add]
      rw [b,← Option.some.inj h,← add_assoc,ZModModule.add_self,zero_add,
        ← e,← add_assoc,ZModModule.add_self,zero_add]
    simp
  rintro rfl
  rw [test,a,b,← add_assoc,← add_assoc,ZModModule.add_self,ZModModule.add_self,zero_add,zero_add,
    ite_eq_left rfl]

theorem permutes (B : Machine p) (z : Word p.m) : Function.Bijective (B.mate z) := by
  apply Finite.injective_iff_bijective.mp
  intro P Q e
  unfold mate at e
  obtain ⟨a,b⟩ := Net.joined e
  have t := add_right_cancel a
  rw [t] at b
  exact parts t (add_right_cancel b)

end Machine

end PolylogExtractors.SplitState

end

/-! ## Prescribing a local answer with exactly the free bits -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format}

/-- Restrict the response map to the first block by zeroing the second. -/
@[expose] def onLeft (B : Machine p) (i : Word p.r) (x : Word p.x) := B.H i (x,0)

theorem plain (B : Machine p) (i : Word p.r) (x y : Word p.x) :
    B.onLeft i (x+y) = B.onLeft i x + B.onLeft i y := by
  rw [onLeft,onLeft,onLeft,← B.add]
  simp

theorem sum (B : Machine p) (i : Word p.r) (x : Word p.x) (U : Word p.q) :
    B.H i (x,U) = B.onLeft i x + B.H i (0,U) := by
  rw [onLeft,← B.add]
  simp

/-- Construct a first block realizing response Q given V and free bits r. -/
@[expose] def prescribe (B : Machine p) (i : Word p.r) (V : Word p.q)
    (Q : p.Response) (r : Word (p.x-p.M)) :=
  Solve.fill p.head (B.onLeft i) (Q + B.H i (0,V)) r

theorem dictated (B : Machine p) (i : Word p.r) (V : Word p.q)
    (Q : p.Response) (r : Word (p.x-p.M)) :
    B.H i (B.prescribe i V Q r,V) = Q := by
  rw [B.sum,prescribe,Solve.solved p.head (show p.M ≤ p.x from p.fits)
    (B.plain i) (B.onto i),add_assoc,
    ZModModule.add_self,add_zero]

theorem complete (B : Machine p) (i : Word p.r) (V : Word p.q) :
    Function.Bijective (fun z : p.Response × Word (p.x-p.M) =>
      B.prescribe i V z.1 z.2) := by
  let e := Equiv.prodCongr (Equiv.addRight (B.H i (0,V))) (Equiv.refl (Word (p.x-p.M)))
  exact (Solve.bijective p.head (show p.M ≤ p.x from p.fits) (B.plain i)
    (B.onto i)).comp e.bijective

/-- Recover the free coordinates remaining after prescribing the response and second block. -/
@[expose] def free (B : Machine p) (i : Word p.r) (Y : p.Core) :=
  (Equiv.ofBijective _ (B.complete i Y.2)).symm Y.1 |>.2

theorem free_after (B : Machine p) (i : Word p.r) (V : Word p.q)
    (Q : p.Response) (r : Word (p.x-p.M)) :
    B.free i (B.prescribe i V Q r,V) = r :=
  congrArg Prod.snd ((Equiv.ofBijective _ (B.complete i V)).symm_apply_apply (Q,r))

theorem recover (B : Machine p) (i : Word p.r) (Y : p.Core) :
    B.prescribe i Y.2 (B.H i Y) (B.free i Y) = Y.1 := by
  obtain ⟨x,V⟩ := Y
  obtain ⟨⟨Q,r⟩,rfl⟩ := (B.complete i V).2 x
  exact (congrArg₂ (B.prescribe i V) (B.dictated i V Q r) (B.free_after i V Q r))

end Machine

end PolylogExtractors.SplitState

end

/-! # A bijection before the auxiliary message bits are dropped -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format}

/-- Complete the right state to realize message z and full key t. -/
@[expose] def place (B : Machine p) (z : Word p.m) (X : p.State) (V : Word p.q)
    (t : Word p.e) (r : Word (p.x-p.M)) : p.State :=
  let s := window p.d 0 t
  let P := B.H (B.T s V) X.1
  let y := B.prescribe (B.T s X.1.2) V (B.mate z P) r
  ((y,V),B.peel X (y,V) t)

/-- Transform a sampling tape into two states decoding to the given internal message. -/
@[expose] def make (B : Machine p) (z : Word p.m) (w : p.Tape) : p.State × p.State :=
  (w.1,B.place z w.1 w.2.1 w.2.2.1 w.2.2.2)

/-- Extract the original sampling tape from any state pair produced by `make`. -/
@[expose] def unpack (B : Machine p) (X Y : p.State) : p.Tape :=
  (X,Y.1.2,B.whole X Y,B.free (B.T (B.key X Y) X.1.2) Y.1)

theorem placed (B : Machine p) (z : Word p.m) (X : p.State) (V : Word p.q)
    (t : Word p.e) (r : Word (p.x-p.M)) :
    B.decode X (B.place z X V t r) = some z := by
  rw [decode,decodeAt,mate_iff]
  simp only [place,answerAt,key,B.right,B.dictated]

theorem unpack_make (B : Machine p) (z : Word p.m) (w : p.Tape) :
    B.unpack (B.make z w).1 (B.make z w).2 = w := by
  obtain ⟨X,V,t,r⟩ := w
  simp only [unpack,make,place,B.right,key,free_after]

theorem make_unpack (B : Machine p) {z : Word p.m} (X Y : p.State)
    (h : B.decode X Y = some z) : B.make z (B.unpack X Y) = (X,Y) := by
  rw [decode,decodeAt,mate_iff,answerAt,answerAt] at h
  unfold key at h
  simp only [make,unpack,place,key,← h,B.recover,Prod.mk.eta,B.left]

theorem exact_tape (B : Machine p) (z : Word p.m) :
    ∃ e : p.Tape ≃ {s : p.State × p.State // B.decode s.1 s.2 = some z},
      ∀ w, (e w).val = B.make z w := by
  refine ⟨⟨fun w => ⟨B.make z w,B.placed _ _ _ _ _⟩,fun s => B.unpack s.val.1 s.val.2,
      B.unpack_make z,?_⟩,fun _ => rfl⟩
  exact fun s => Subtype.ext (B.make_unpack _ _ s.property)

end Machine

end PolylogExtractors.SplitState

end

/-! ## Removing auxiliary message bits preserves the uniform fibres -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

/-- Equivalences for states, messages and random tapes.
`Format.layout` groups consecutive bits and transports the sizes. -/
structure Layout (p : Format) (n m f t : ℕ) where
  /-- Bijection interpreting each external n-bit share as a structured state. -/
  state : Word n ≃ p.State
  /-- Combine the external message and f auxiliary bits into the internal message. -/
  message : Word m × Word f ≃ Word p.m
  /-- Split external random bits bijectively into auxiliary message bits and the machine tape. -/
  tape : Word t ≃ Word f × p.Tape

variable {p : Format} {n m f t : ℕ}

/-- Perfect correctness with exactly one tape for each point of the fibre. -/
@[expose] def Exact (E : Encoder n m t) (D : Decoder n m) :=
  ∀ z, ∃ e : Word t ≃ {s : WordPair n // D s = some z}, ∀ w, (e w).val = E z w

namespace Layout

variable (L : Layout p n m f t) (B : Machine p)

/-- Discard the auxiliary bits of an internal message. -/
@[expose] def recover (h : Word p.m) : Word m := (L.message.symm h).1

/-- Encode the message with random auxiliary bits and serialize both sampled states. -/
@[expose] def encode (z : Word m) (w : Word t) : WordPair n :=
  let u := L.tape w
  let v := B.make (L.message (z,u.1)) u.2
  (L.state.symm v.1,L.state.symm v.2)

/-- Parse the two shares, decode and drop auxiliary bits, preserving rejection. -/
@[expose] def decode (s : WordPair n) :=
  (B.decode (L.state s.1) (L.state s.2)).map L.recover

theorem restore (z : Word m) (w : Word t) :
    L.decode B (L.encode B z w) = some z := by
  simp only [decode,encode,Equiv.apply_symm_apply]
  rw [Machine.make,B.placed]
  simp [recover]

theorem complete (z : Word m) (s : WordPair n) (h : L.decode B s = some z) :
    ∃! w, L.encode B z w = s := by
  let X := L.state s.1
  let Y := L.state s.2
  change (B.decode X Y).map L.recover = some z at h
  obtain ⟨a,u,v⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨z',r⟩,rfl⟩ := L.message.surjective a
  simp only [recover,Equiv.symm_apply_apply] at v
  subst z'
  refine ⟨L.tape.symm (r,B.unpack X Y),?_,?_⟩
  · simp only [encode,Equiv.apply_symm_apply,B.make_unpack _ _ u]
    simp [X,Y]
  intro w e
  have a : B.make (L.message (z,(L.tape w).1)) (L.tape w).2 = (X,Y) := by
    simpa only [encode,Equiv.apply_symm_apply] using
      congrArg (fun t : WordPair n => (L.state t.1,L.state t.2)) e
  have c : B.decode X Y = some (L.message (z,(L.tape w).1)) := by
    have q := congrArg (fun t => B.decode t.1 t.2) a.symm
    exact q.trans (B.placed _ _ _ _ _)
  have b := (Prod.mk.inj (L.message.injective (Option.some.inj (c.symm.trans u)))).2
  apply L.tape.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext b
  have d := congrArg (fun t => B.unpack t.1 t.2) a
  exact (B.unpack_make _ _).symm.trans d

theorem bijective : Exact (L.encode B) (L.decode B) := by
  intro z
  let e : Word t → {s : WordPair n // L.decode B s = some z} :=
    fun w => ⟨L.encode B z w,L.restore B z w⟩
  have a : Function.Bijective e := by
    refine ⟨fun x y h => (L.complete B z _ (L.restore B z y)).unique
      (congrArg Subtype.val h) rfl,?_⟩
    intro s
    obtain ⟨w,g,_⟩ := L.complete B z s.val s.property
    exact ⟨w,Subtype.ext g⟩
  exact ⟨Equiv.ofBijective e a,fun _ => rfl⟩

end Layout

end PolylogExtractors.SplitState

end

/-! ## Exact uniform sampling on the entire decoding fibre -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exact
variable {n m t : ℕ} {E : Encoder n m t} {D : Decoder n m}

theorem correct (u : Exact E D) (z : Word m) (r : Word t) : D (E z r) = some z := by
  obtain ⟨e,h⟩ := u z
  rw [← h]
  exact (e r).property

theorem uniform (u : Exact E D) (z : Word m) (s : WordPair n) :
    marginalLaw (fair t) (E z) s =
      if D s = some z then 1/(Nat.card {x : WordPair n // D x = some z} : ℝ) else 0 := by
  obtain ⟨e,h⟩ := u z
  by_cases b : D s = some z
  · let x : {x : WordPair n // D x = some z} := ⟨s,b⟩
    obtain ⟨r,v⟩ := e.surjective x
    have a (l : Word t) : E z l = s ↔ l = r := by
      rw [← h,← e.injective.eq_iff,v]
      exact ⟨fun g => Subtype.ext g,fun g => congrArg Subtype.val g⟩
    rw [ite_eq_left b,← Nat.card_congr e,Nat.card_eq_fintype_card,TV.card_real]
    simp [marginalLaw,a,fair]
  have a (r : Word t) : E z r ≠ s := fun t => b (t ▸ u.correct z r)
  simp [marginalLaw,a,b]

end Exact

end PolylogExtractors.SplitState

end

/-! ## Bit layouts and the exact tape length -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Format

/-- Number of random bits in a machine tape before auxiliary message bits. -/
@[expose] def length (p : Format) := p.n+(p.q+(p.e+(p.x-p.M)))

/-- Concatenate the data and index blocks into one core word. -/
@[expose] def coreBits (p : Format) : p.Core ≃ Word (p.x+p.q) := Fin.appendEquiv _ _

/-- Serialize a local core followed by its pad. -/
@[expose] def stateBits (p : Format) : p.State ≃ Word p.n :=
  (Equiv.prodCongr p.coreBits (Equiv.refl (Word p.e))).trans (Fin.appendEquiv _ _)

/-- Serialize the state, second block, full key and remaining free bits. -/
@[expose] def tapeBits (p : Format) : p.Tape ≃ Word p.length :=
  (Equiv.prodCongr p.stateBits
    ((Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv p.e (p.x-p.M))).trans
      (Fin.appendEquiv _ _))).trans (Fin.appendEquiv _ _)

theorem length_eq (p : Format) : p.length + p.M = 2*p.n := by
  have := p.fits
  unfold length n M
  omega

/-- Transport binary words between provably equal lengths without changing any bits. -/
@[expose] def warp {a b : ℕ} (e : a = b) : Word a ≃ Word b :=
  ⟨Strip.relabel e,Strip.relabel e.symm,by cases e; exact fun _ => rfl,
    by cases e; exact fun _ => rfl⟩

/-- Canonical serialization of shares, extended messages and tapes with f auxiliary bits. -/
@[expose] def layout (p : Format) {n m f : ℕ} (u : n = p.n) (v : m+f = p.m) :
    Layout p n m f (f+p.length) where
  state := (warp u).trans p.stateBits.symm
  message := (Fin.appendEquiv m f).trans (warp v)
  tape := (Fin.appendEquiv f p.length).symm.trans
    (Equiv.prodCongr (Equiv.refl _) p.tapeBits.symm)

end Format

end PolylogExtractors.SplitState

end

/-! ## Connecting padded words and field elements -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {j : ℕ} {p : Format}

/-- Derive three field words from the two local index blocks. -/
abbrev Kit (p : Format) := Word p.q → Word p.q → Word (p.e+(p.e+p.e))
/-- Compute the required a-bit tag sum from two m-bit bodies. -/
abbrev Check (p : Format) := Word p.m → Word p.m → Word p.a

variable (c : p.e = deg j) (G : Kit p)

/-- Identify e-bit words with field elements when e equals the extension degree. -/
@[expose] def word {e : ℕ} (u : e = deg j) : Word e ≃ K j :=
  (Format.warp u).trans (bits j).symm.toEquiv

/-- Split 3e bits into a field evaluation point, offset and multiplier. -/
@[expose] def triple {e : ℕ} (u : e = deg j) : Word (e+(e+e)) ≃ Draw j :=
  (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (word u)
    ((Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr (word u) (word u))))

/-- Pair the first core block with the pad interpreted as a field element. -/
@[expose] def line (X : p.State) : Piece p.x j := (X.1.1,word c X.2)

/-- Evaluate the two padded pieces at a prescribed draw and return binary coordinates. -/
@[expose] def atDraw (X Y : p.State) (w : Draw j) :=
  (word c).symm (read (line (p := p) c X) (line (p := p) c Y) w)

/-- Full key using the field draw derived from both index blocks. -/
@[expose] def whole (X Y : p.State) :=
  atDraw (p := p) c X Y (triple c (G X.1.2 Y.1.2))

/-- Invert the field evaluation to find the right pad realizing target t. -/
@[expose] def peel (X : p.State) (y : p.Core) (t : Word p.e) :=
  (word c).symm (undo (line (p := p) c X) y.1 (triple c (G X.1.2 y.2)) (word c t))

end Salt

end PolylogExtractors.SplitState

end

/-! ## Surjectivity on a prescribed initial block -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
variable {s n m k l u : ℕ} {H : Word s → Word n → Word m}

theorem append_zero (x : Word l) (q : ℕ) : window (l+q) 0 x = Fin.append x (0 : Word q) := by
  funext i
  cases i using Fin.addCases
  · simp only [Fin.append_left,window,zero_add,Fin.val_castAdd,Window.get]
  · simp only [Fin.append_right,window,zero_add,Fin.val_natAdd,digit,Pi.zero_apply]
    split
    · omega
    rfl

/-- Keep a seed’s map if it is onto after resizing `l` bits to `n`. Otherwise take the first `m`
bits, padding with zeros as needed. -/
@[expose] def fix (l : ℕ) (E : Word s → Word n → Word m) :=
  Repair.replace (window (n := l) n 0) (window (n := l) n 0) (window m 0) E

theorem onto (hl : l ≤ n) (hm : m ≤ l) (E : Word s → Word n → Word m) (r : Word s) :
    Function.Surjective (fix l E r ∘ window n 0 : Word l → Word m) := by
  have g : Function.Surjective (window (n := n) m 0 ∘ window n 0 : Word l → Word m) := by
    intro z
    obtain ⟨x,hx⟩ := Window.onto hm z
    refine ⟨x,?_⟩
    rw [Function.comp_apply,← hx]
    funext i
    simpa only [window,zero_add,Fin.val_castLE] using
      (congrFun (Density.crop_pad hl x) (i.castLE hm)).trans (Window.get x (i.castLE hm)).symm
  exact (Repair.fills_replace ⟨g,g⟩ E r).1

theorem full (h : Strong H k (u+3)) (hk : k ≤ l) (hl : l ≤ n) : Strong (fix l H) k u :=
  Repair.changed_strength h (Compression.pad hl) (Compression.pad hl)
    (fun x y => Window.add x y _ _) (fun x y => Window.add x y _ _)
    (fun x y => Window.add x y _ _) hk

end Index

end PolylogExtractors.SplitState

end

/-! ## Charging the same exceptional seeds for a shorter output -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open Readout Repair Lengths
variable {s n m k l u a d : ℕ} {H : Word s → Word n → Word m}

theorem truncated (h : Strong H k (u+3)) (hk : k ≤ l) (hl : l ≤ n)
    (hp : Sound (fun r x => window d 0 (H r x)) a (1 / (2:ℝ)^(u+3))) :
    Sound (fun r x => window d 0 (fix l H r x)) a (1 / (2:ℝ)^u) := by
  intro p e
  let L := window (n := l) n 0
  obtain ⟨T,r,w⟩ := TV.optimal (fair s) p (fun _ _ => 1) (fun z _ => z)
    (fun z x => window d 0 (fix l H z x))
  have a₁ : TV.score (fair s) p (fun _ _ => 1) (fun z _ => z)
      (fun z x => window d 0 (H z x)) T ≤ 1/(2:ℝ)^(u+3) :=
    (TV.bounded r).trans (hp p e)
  have t (z : Word s) :
      ∑ x, p x*(T z (window d 0 (fix l H z x))-avg (T z)) ≤
        (∑ x, p x*(T z (window d 0 (H z x))-avg (T z))) + bad (H z ∘ L) := by
    rw [← one_mul (bad _),← e.2.1,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (e.1 x)
    by_cases g : Function.Surjective (H z ∘ L)
    · unfold L at g
      simp [fix,replace,fills,bad,L,g]
    have b := (r z (window d 0 (fix l H z x))).2
    have c := (r z (window d 0 (H z x))).1
    rw [bad,ite_eq_right g]
    linarith
  rw [← w,hash_score]
  apply (Avg.mono t).trans
  rw [Avg.add,← hash_score]
  refine (add_le_add a₁ (bad_mass h L (Compression.pad hl)
    (fun x y => Window.add x y _ _) hk)).trans ?_
  rw [pow_add]
  field_simp
  norm_num

end Index

end PolylogExtractors.SplitState

end

/-! ## Independent seed blocks for the two answer lengths -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open Readout

variable {n j m s k l u h : ℕ} {A : Word s → Word n → Word j}
    {E : Word s → Word n → Word (m-j)}

/-- Combine two hash outputs using separate seed halves and retain the first m bits. -/
@[expose] def both (m : ℕ) (A : Word s → Word n → Word j)
    (E : Word s → Word n → Word (m-j)) (z : Word (s+s)) (x : Word n) :=
  window m 0 (extend A E z x)

theorem both_strong (hj : j ≤ m) (ha : Strong A h (u+5)) (he : Strong E l (u+5))
    (hk : h ≤ k) (hl : j + l + (u+5) ≤ k) : Strong (both m A E) k (u+3) := by
  refine ⟨fun z x y => ?_,?_⟩
  · simp only [both,extend,ha.1,he.1,Net.plus,Window.add]
  have f : Sound A k (1 / (2:ℝ)^(u+5)) := Sound.mono ha.2 hk le_rfl
  have g : Sound E l (1 / (2:ℝ)^(u+5)) := he.2
  have r := prefix_sound (D := m) (extend_sound f g hl (by positivity)) (by omega)
  apply Sound.mono r le_rfl
  simp only [pow_add]
  field_simp
  norm_num

theorem both_prefix (hj : j ≤ m) (ha : Strong A h (u+5)) :
    Sound (fun r x => window j 0 (both m A E r x)) h (1 / (2:ℝ)^(u+3)) := by
  have eq (z : Word (s+s)) (x : Word n) :
      window j 0 (both m A E z x) = A (window s 0 z) x := by
    have take (y : Word (j+(m-j))) : window j 0 (window m 0 y) = window j 0 y := by
      funext i
      simpa only [window,zero_add,Fin.val_castLE] using Window.get (window m 0 y) (i.castLE hj)
    rw [both,take,extend,Lengths.appended]
  simp only [eq]
  apply Sound.mono (pad_sound (E := A) ha.2 (Nat.le_add_right s s)) le_rfl
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end Index

end PolylogExtractors.SplitState

end
