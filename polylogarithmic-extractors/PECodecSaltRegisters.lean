module

public import PECodecScreenLaw

public section
noncomputable section

/-! # Recovering total variation from the one-sided event bounds -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Code
variable {n m t c h : ℕ} {δ : ℝ} {D : Decoder n m} {E : Encoder n m t}
    {T : Type} [Fintype T] {H : Word n → Word n → T}

@[expose] def Binary (U : T → ℝ) := ∀ t, U t = 0 ∨ U t = 1

omit [Fintype T] in
theorem Binary.unit {U : T → ℝ} (u : Binary U) : unitTest U := by
  intro t
  rcases u t with e|e <;> rw [e] <;> norm_num

theorem distribution {p q : T → ℝ} (a : ∑ t, p t = 1) (b : ∑ t, q t = 1)
    (e : ∀ U : T → ℝ, Binary U → (∑ t, p t * U t) - (∑ t, q t * U t) ≤ δ) :
    tv p q ≤ δ := by
  let U (t : T) : ℝ := if q t ≤ p t then 1 else 0
  have h : Binary U := by
    intro t
    unfold U
    split <;> simp
  have hz : ∑ t, (p t - q t) = 0 := by rw [sum_sub_distrib,a,b,sub_self]
  rw [tv,← TV.positive hz]
  refine le_trans ?_ (e U h)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sub_mul,pos]
  unfold U
  split
  · next ht => rw [max_eq_left (sub_nonneg.mpr ht),mul_one]
  next ht => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),mul_zero]

theorem tv_le {p q : T → ℝ} (a : ∑ t, p t = 1) (b : ∑ t, q t = 1)
    (e : ∀ U : T → ℝ, unitTest U → (∑ t, p t * U t) - (∑ t, q t * U t) ≤ δ) :
    tv p q ≤ δ :=
  distribution a b fun U h => e U h.unit

theorem ambient_sum (F : Table n ℝ) :
    (∑ s, independent n s * F s.1 s.2) = ambient F := by
  rw [Fintype.sum_prod_type]
  simp only [independent,mul_assoc,← mul_sum,Bit.fair_avg]
  rfl

theorem tv_view {R : WordPair n → T} (z : Word m)
    (e : ∀ U : T → ℝ, Binary U →
      let F := fun x y => U (R (x,y))
      sample E z F - ambient F ≤ δ) :
    tv (marginalLaw (fair t) (fun u => R (E z u)))
       (marginalLaw (independent n) R) ≤ δ := by
  have b : ∑ x, independent n x = 1 := by
    simpa only [mul_one,ambient,Avg.const] using ambient_sum (n := n) (fun _ _ => 1)
  refine distribution ((Net.marg_sum _ _).trans (Net.Board.fair_sum t))
    ((Net.marg_sum _ _).trans b) ?_
  intro U h
  rw [← Compression.moved,← Compression.moved,Bit.fair_avg]
  have g := ambient_sum (n := n) (fun x y => U (R (x,y)))
  simp only [Prod.mk.eta] at g
  rw [g]
  exact e U h

end Code

end PolylogExtractors.SplitState

end

/-! ## Field arithmetic for a prescribed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {j N x : I → ℕ} {V : I → ℕ → ℕ}

abbrev FieldProg (N : I → ℕ) (V : I → ℕ → ℕ) (f : (i : I) → K (j i)) :=
  Program N V (fun i => encoded (f i))

structure DrawProg (N : I → ℕ) (V : I → ℕ → ℕ) (w : (i : I) → Draw (j i)) : Prop where
  c : FieldProg N V (fun i => (w i).1)
  r : FieldProg N V (fun i => (w i).2.1)
  f : FieldProg N V (fun i => (w i).2.2)

variable {L R : (i : I) → Piece (x i) (j i)} {w : (i : I) → Draw (j i)}
    {t : (i : I) → K (j i)} (d : Small N V (fun i => q (j i)))

include d

theorem nz_program (p : FieldProg N V t) : FieldProg N V (fun i => nz (t i)) := by
  refine (Program.branch p (Program.compact d) p).agree fun i => ?_
  have e : encoded (t i) = 0 ↔ t i = 0 := by
    constructor
    · intro h
      exact (Tower.bits _).injective (Place.inj (h.trans (by simp [number])))
    · intro h
      simp [h,encoded,number]
  simp only [e,nz]
  split <;> rfl

theorem eval_program (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (R i).1)) (B : FieldProg N V (fun i => (R i).2))
    (c : FieldProg N V t) :
    FieldProg N V (fun i => eval (L i) (R i) (t i)) :=
  Program.addK d.degree (Program.addK d.degree A (Program.mulK d B c))
    (Program.mulK d (Program.pointK d (l.add l) c (X.concat Y l)) (Program.powK d c (.const 2)))

theorem read_program (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (R i).1)) (B : FieldProg N V (fun i => (R i).2))
    (g : DrawProg N V w) : FieldProg N V (fun i => read (L i) (R i) (w i)) :=
  Program.addK d.degree g.r (Program.mulK d (nz_program d g.f)
    (eval_program (L := L) (R := R) d l X A Y B (nz_program d g.c)))

theorem undo_program {y : (i : I) → Word (x i)} (l : Small N V x)
    (X : Program N V (fun i => number (L i).1)) (A : FieldProg N V (fun i => (L i).2))
    (Y : Program N V (fun i => number (y i))) (g : DrawProg N V w) (u : FieldProg N V t) :
    FieldProg N V (fun i => undo (L i) (y i) (w i) (t i)) := by
  have c := nz_program d g.c
  have f := MultiShift.inverse_program d (nz_program d g.f)
  have t₁ := Program.mulK d f (Program.addK d.degree u g.r)
  have t₂ := Program.mulK d (Program.pointK d (l.add l) c (X.concat Y l))
    (Program.powK d c (.const 2))
  exact Program.mulK d (Program.addK d.degree (Program.addK d.degree t₁ A) t₂)
    (MultiShift.inverse_program d c)

end Salt

end PolylogExtractors.SplitState

end

/-! ## The local operations needed for the two uniform programs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

abbrev Has {d : I → ℕ} (n : I → ℕ) (v : I → ℕ → ℕ) (x : (i : I) → Word (d i)) :=
  Program n v (fun i => number (x i))

structure HasState (n : I → ℕ) (v : I → ℕ → ℕ) {p : I → Format}
    (X : (i : I) → (p i).State) : Prop where
  front : Has n v (fun i => (X i).1.1)
  block : Has n v (fun i => (X i).1.2)
  pad : Has n v (fun i => (X i).2)

structure Sizes (n : I → ℕ) (v : I → ℕ → ℕ) (p : I → Format) : Prop where
  x : Small n v (fun i => (p i).x)
  q : Small n v (fun i => (p i).q)
  e : Small n v (fun i => (p i).e)
  d : Small n v (fun i => (p i).d)
  m : Small n v (fun i => (p i).m)
  a : Small n v (fun i => (p i).a)

theorem Sizes.M (s : Sizes n v p) : Small n v (fun i => (p i).M) := s.m.add s.a
theorem Sizes.N (s : Sizes n v p) : Small n v (fun i => (p i).n) := (s.x.add s.q).add s.e
theorem Sizes.L (s : Sizes n v p) : Small n v (fun i => (p i).length) :=
  s.N.add (s.q.add (s.e.add (s.x.sub s.M)))

structure Gates (n : I → ℕ) (v : I → ℕ → ℕ) {p : I → Format}
    (B : (i : I) → Machine (p i)) : Prop extends Sizes n v p where
  short : ∀ {s : (i : I) → Word (p i).d} {u : (i : I) → Word (p i).q},
    Has n v s → Has n v u → Has n v (fun i => (B i).T (s i) (u i))
  long : ∀ {r : (i : I) → Word (p i).r} {x : (i : I) → Word (p i).x}
    {u : (i : I) → Word (p i).q},
    Has n v r → Has n v x → Has n v u → Has n v (fun i => (B i).H (r i) (x i,u i))
  columns : ∀ {r : (i : I) → Word (p i).r}, Has n v r →
    Has (fun z : Steps (fun i => (p i).x) => n z.1) (Program.indexed v (fun i => (p i).x))
      (fun z => (B z.1).onLeft (r z.1) (Echelon.axis z.2))
  check : ∀ {x y : (i : I) → Word (p i).m},
    Has n v x → Has n v y → Has n v (fun i => (B i).check (x i) (y i))
  key : ∀ {X Y : (i : I) → (p i).State},
    HasState n v X → HasState n v Y → Has n v (fun i => (B i).key (X i) (Y i))
  pad : ∀ {X : (i : I) → (p i).State} {y : (i : I) → Word (p i).x}
      {V : (i : I) → Word (p i).q} {t : (i : I) → Word (p i).e},
    HasState n v X → Has n v y → Has n v V → Has n v t →
      Has n v (fun i => (B i).peel (X i) (y i,V i) (t i))

end PolylogExtractors.SplitState

end

/-! ## Computing the check, the required response and its preimage -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
open Machine

theorem body_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    (u : Has n v P) : Has n v (fun i => body (P i)) :=
  Program.extract u g.m (.const 0)

theorem tag_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    (u : Has n v P) : Has n v (fun i => tag (P i)) :=
  Program.extract u g.a g.m

theorem mate_read (g : Gates n v B) {P : (i : I) → (p i).Response}
    {z : (i : I) → Word (p i).m} (e : Has n v z) (u : Has n v P) :
    Has n v (fun i => (B i).mate (z i) (P i)) := by
  have t := g.body_read u
  have d := Program.binarySum g.m t e
  exact d.concat (Program.binarySum g.a (g.tag_read u) (g.check t d)) g.m

theorem preimage (g : Gates n v B) {Q : (i : I) → (p i).Response}
    {r : (i : I) → Word (p i).r} {V : (i : I) → Word (p i).q}
    {f : (i : I) → Word ((p i).x-(p i).M)}
    (k : Has n v r) (u : Has n v V) (w : Has n v Q) (a : Has n v f) :
    Has n v (fun i => (B i).prescribe (r i) (V i) (Q i) (f i)) := by
  have z : Has n v (fun i => (0 : Word (p i).x)) :=
    (Program.const 0).agree fun _ => by simp [number]
  exact Solve.program_fill g.x g.M (fun i => (p i).head) (fun i => (B i).plain (r i))
    (g.columns k) (Program.binarySum g.M w (g.long k z u)) a

theorem placed (g : Gates n v B) {z : (i : I) → Word (p i).m}
    {X : (i : I) → (p i).State} {V : (i : I) → Word (p i).q}
    {t : (i : I) → Word (p i).e} {f : (i : I) → Word ((p i).x-(p i).M)}
    (e : Has n v z) (a : HasState n v X) (u : Has n v V) (b : Has n v t) (w : Has n v f) :
    HasState n v (fun i => (B i).place (z i) (X i) (V i) (t i) (f i)) := by
  have s := Program.extract b g.d (.const 0)
  have P := g.long (g.short s u) a.front a.block
  have y := g.preimage (g.short s a.block) u (g.mate_read e P) w
  exact ⟨y,u,g.pad a y u b⟩

end Gates

end PolylogExtractors.SplitState

end

/-! ## Decoding using the programs for the local operations -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
open Machine

theorem tested {a : Format} (D : Machine a) (P Q : a.Response) :
    (if number (tag P+tag Q) = number (D.check (body P) (body Q)) then
      number (body P+body Q)+1 else 0) = answer (D.test P Q) := by
  by_cases e : tag P+tag Q = D.check (body P) (body Q) <;> simp [test,e,Place.inj.eq_iff,answer]

theorem decode (g : Gates n v B) {X Y : (i : I) → (p i).State}
    (a : HasState n v X) (b : HasState n v Y) :
    Program n v (fun i => answer ((B i).decode (X i) (Y i))) := by
  have s := g.key a b
  have P := g.long (g.short s b.block) a.front a.block
  have Q := g.long (g.short s a.block) b.front b.block
  have u := g.body_read P
  have w := g.body_read Q
  have z := Program.binarySum g.m u w
  have d := Program.binarySum g.a (g.tag_read P) (g.tag_read Q)
  refine (d.chooseEQ (g.check u w) (z.add (.const 1)) (.const 0)).agree fun i => ?_
  exact tested (B i) _ _

theorem answer_code {a m : ℕ} (o : Option (Word m)) :
    answer (o.map (window a 0)) =
      if answer o = 0 then 0 else (answer o - 1) % 2^a + 1 := by
  cases o
  · rfl
  simp [answer,Window.as_word,Place.number_word]

theorem shorten (g : Gates n v B) {X Y : (i : I) → (p i).State}
    {m : I → ℕ} (a : HasState n v X) (b : HasState n v Y) (l : Small n v m) :
    Program n v (fun i => answer (((B i).decode (X i) (Y i)).map (window (m i) 0))) := by
  have z := g.decode a b
  exact (z.branch (.const 0) (((z.sub (.const 1)).mod l.shift).add (.const 1))).agree
    fun i => (answer_code _).symm

end Gates

end PolylogExtractors.SplitState

end

/-! ## Reading the fixed layout and the compressed tape -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Sizes
variable {a b : I → ℕ}

theorem divide {u : (i : I) → Word (a i)} {w : (i : I) → Word (b i)}
    (z : Has n v (fun i => Fin.append (u i) (w i))) (l : Small n v a) (r : Small n v b) :
    Has n v u ∧ Has n v w :=
  ⟨(Program.extract z l (.const 0)).agree (fun _ => congrArg number (Lengths.appended _ _)),
    (Program.extract z r l).agree (fun _ => congrArg number (Readout.window_append_right _ _))⟩

theorem pieces {X : (i : I) → (p i).State} (s : Sizes n v p)
    (z : Has n v (fun i => (p i).stateBits (X i))) : HasState n v X := by
  obtain ⟨w,t⟩ := divide (u := fun i => (p i).coreBits (X i).1)
    (w := fun i => (X i).2) z (s.x.add s.q) s.e
  obtain ⟨x,y⟩ := divide (u := fun i => (X i).1.1) (w := fun i => (X i).1.2) w s.x s.q
  exact ⟨x,y,t⟩

theorem together {X : (i : I) → (p i).State} (s : Sizes n v p) (z : HasState n v X) :
    Has n v (fun i => (p i).stateBits (X i)) :=
  (Program.concat z.front z.block s.x).concat z.pad (s.x.add s.q)

theorem random {w : (i : I) → (p i).Tape} (s : Sizes n v p)
    (z : Has n v (fun i => (p i).tapeBits (w i))) :
    HasState n v (fun i => (w i).1) ∧ Has n v (fun i => (w i).2.1) ∧
    Has n v (fun i => (w i).2.2.1) ∧ Has n v (fun i => (w i).2.2.2) := by
  have l := s.x.sub s.M
  obtain ⟨a,b⟩ := divide (u := fun i => (p i).stateBits (w i).1)
    (w := fun i => Fin.append (w i).2.1 (Fin.append (w i).2.2.1 (w i).2.2.2))
      z s.N (s.q.add (s.e.add l))
  obtain ⟨c,d⟩ := divide b s.q (s.e.add l)
  exact ⟨s.pieces a,c,divide d s.e l⟩

end Sizes

end PolylogExtractors.SplitState

end

/-! ## Decoding and encoding the three field registers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j e : I → ℕ} {V : I → ℕ → ℕ}

theorem word_program (c : ∀ i, e i = deg (j i)) {x : (i : I) → Word (e i)}
    (t : Has N V x) : FieldProg N V (fun i => word (c i) (x i)) :=
  Program.toField (j := j) (w := fun i => Format.warp (c i) (x i))
    (Program.agree t fun i => (Strip.relabel_value (c i) (x i)).symm)

theorem print_program (c : ∀ i, e i = deg (j i)) {x : (i : I) → K (j i)}
    (t : FieldProg N V x) : Has N V (fun i => (word (c i)).symm (x i)) :=
  Program.agree t fun i => (Strip.relabel_value (c i).symm (bits _ (x i))).symm

theorem triple_program (c : ∀ i, e i = deg (j i)) (w : Small N V e)
    {x : (i : I) → Word (e i+(e i+e i))}
    (t : Has N V x) : DrawProg N V (fun i => triple (c i) (x i)) := by
  let y i := (Fin.appendEquiv (e i) (e i+e i)).symm (x i)
  let z i := (Fin.appendEquiv (e i) (e i)).symm (y i).2
  have h : Has N V (fun i => Fin.append (y i).1 (y i).2) :=
    Program.agree t fun i => congrArg number ((Fin.appendEquiv _ _).apply_symm_apply (x i)).symm
  obtain ⟨f,g⟩ := Sizes.divide h w (w.add w)
  have l : Has N V (fun i => Fin.append (z i).1 (z i).2) :=
    Program.agree g fun i => congrArg number ((Fin.appendEquiv _ _).apply_symm_apply (y i).2).symm
  obtain ⟨a,b⟩ := Sizes.divide l w w
  exact ⟨word_program c f,word_program c a,word_program c b⟩

end Salt

end PolylogExtractors.SplitState

end
