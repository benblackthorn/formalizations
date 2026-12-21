module

public import PECodecExtend

public section
noncomputable section

/-! # A square extension keeping the original output as the initial block -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Solve
variable {n m : ℕ} {A : Word n → Word m}

@[expose] def test (A : Word n → Word m) (i : ℕ) :=
  if Function.Surjective (row A i) then 0 else 1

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
  x : ℕ
  q : ℕ
  e : ℕ
  d : ℕ
  r : ℕ
  m : ℕ
  a : ℕ
  head : 0 < x
  fits : m+a ≤ x
  seed : d ≤ e

namespace Format

@[expose] def n (p : Format) := p.x+p.q+p.e
@[expose] def M (p : Format) := p.m+p.a
abbrev Core (p : Format) := Word p.x × Word p.q
abbrev State (p : Format) := p.Core × Word p.e
abbrev Response (p : Format) := Word p.M
abbrev Tape (p : Format) := p.State × Word p.q × Word p.e × Word (p.x-p.M)

end Format

/-- The crossed reads and a seed whose full word can be prescribed
by changing only the second pad. -/
structure Machine (p : Format) where
  whole : p.State → p.State → Word p.e
  peel : p.State → p.Core → Word p.e → Word p.e
  right : ∀ X y t, whole X (y,peel X y t) = t
  left : ∀ X y B, peel X y (whole X (y,B)) = B
  T : Word p.d → Word p.q → Word p.r
  H : Word p.r → p.Core → p.Response
  add : ∀ i x y, H i (x+y) = H i x + H i y
  onto : ∀ i, Function.Surjective (fun x => H i (x,0))
  check : Word p.m → Word p.m → Word p.a

namespace Machine
variable {p : Format}

@[expose] def body (P : p.Response) := window p.m 0 P
@[expose] def tag (P : p.Response) := window p.a p.m P

@[expose] def key (B : Machine p) (X Y : p.State) := window p.d 0 (B.whole X Y)

@[expose] def answerAt (B : Machine p) (s : Word p.d) (X Y : p.State) :=
  B.H (B.T s Y.1.2) X.1

@[expose] def test (B : Machine p) (P Q : p.Response) : Option (Word p.m) :=
  if tag P + tag Q = B.check (body P) (body Q) then
    some (body P + body Q) else none

@[expose] def decodeAt (B : Machine p) (s : Word p.d) (X Y : p.State) :=
  B.test (B.answerAt s X Y) (B.answerAt s Y X)

@[expose] def decode (B : Machine p) (X Y : p.State) := B.decodeAt (B.key X Y) X Y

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

@[expose] def onLeft (B : Machine p) (i : Word p.r) (x : Word p.x) := B.H i (x,0)

theorem plain (B : Machine p) (i : Word p.r) (x y : Word p.x) :
    B.onLeft i (x+y) = B.onLeft i x + B.onLeft i y := by
  rw [onLeft,onLeft,onLeft,← B.add]
  simp

theorem sum (B : Machine p) (i : Word p.r) (x : Word p.x) (U : Word p.q) :
    B.H i (x,U) = B.onLeft i x + B.H i (0,U) := by
  rw [onLeft,← B.add]
  simp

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
