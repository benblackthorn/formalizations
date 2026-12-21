module

public import PECodecSaltRegisters

public section
noncomputable section

/-! # The field read and its inverse in a common register environment -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j h v : I → ℕ} {V : I → ℕ → ℕ} {p : I → Format}
    {G : (i : I) → Kit (p i)} {Φ : (i : I) → Check (p i)} {A : ℕ} {a : JointCells.Kit A}

structure Circuit (N : I → ℕ) (V : I → ℕ → ℕ) {p : I → Format} (j : I → ℕ)
    (G : (i : I) → Kit (p i)) (Φ : (i : I) → Check (p i)) : Prop extends Sizes N V p where
  field : Small N V (fun i => Tower.q (j i))
  gen : ∀ {U W : (i : I) → Word (p i).q}, Has N V U → Has N V W →
    Has N V (fun i => G i (U i) (W i))
  tag : ∀ {u w : (i : I) → Word (p i).m}, Has N V u → Has N V w →
    Has N V (fun i => Φ i (u i) (w i))

namespace Circuit
variable (d : Circuit N V j G Φ) (c : ∀ i, (p i).e = deg (j i))
include d

theorem direct {X Y : (i : I) → (p i).State} (x : HasState N V X) (y : HasState N V Y) :
    Has N V (fun i => whole (p := p i) (c i) (G i) (X i) (Y i)) :=
  print_program c (read_program (L := fun i => line (p := p i) (c i) (X i))
    (R := fun i => line (p := p i) (c i) (Y i)) d.field d.x
    x.front (word_program c x.pad) y.front (word_program c y.pad)
    (triple_program c d.e (d.gen x.block y.block)))

theorem invert {X : (i : I) → (p i).State} {y : (i : I) → Word (p i).x}
    {W : (i : I) → Word (p i).q} {t : (i : I) → Word (p i).e}
    (x : HasState N V X) (u : Has N V y) (w : Has N V W) (z : Has N V t) :
    Has N V (fun i => peel (p := p i) (c i) (G i) (X i) (y i,W i) (t i)) :=
  print_program c (undo_program (L := fun i => line (p := p i) (c i) (X i))
    d.field d.x x.front (word_program c x.pad) u
    (triple_program c d.e (d.gen x.block w)) (word_program c z))

end Circuit
end Salt

end PolylogExtractors.SplitState

end

/-! ## Choosing a fallback projection by an exact rank test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
variable {I : Type} {n m l N : I → ℕ} {v : I → ℕ → ℕ}
    {F : (i : I) → Word (n i) → Word (m i)}
    {x : (i : I) → Word (n i)}

theorem select (L : Small N v l) (M : Small N v m) (P : ∀ i, 0 < l i)
    (A : ∀ i u w, F i (u+w) = F i u + F i w)
    (C : Has (fun z : Steps l => N z.1) (Program.indexed v l)
       (fun z => F z.1 (window (n z.1) 0 (Echelon.axis z.2))))
    (X : Has N v x) (E : Has N v (fun i => F i (x i))) :
    Has N v (fun i =>
      (if Function.Surjective (F i ∘ window (n := l i) (n i) 0) then F i else window (m i) 0)
        (x i)) := by
  have t := Echelon.program_rank
    (L := fun i => F i ∘ window (n := l i) (n i) 0) L M P
    (fun i u w => by rw [Function.comp_apply, Window.add, A]; rfl) C
  refine (t.branch (Program.extract X M (.const 0)) E).agree fun i => ?_
  by_cases g : Function.Surjective (F i ∘ window (n := l i) (n i) 0) <;>
    simp [Program.truth,g]

theorem selected {s : I → ℕ} (L : Small N v l) (M : Small N v m) (P : ∀ i, 0 < l i)
    (H : (i : I) → Word (s i) → Word (n i) → Word (m i)) (r : (i : I) → Word (s i))
    (A : ∀ i u w, H i (r i) (u+w) = H i (r i) u + H i (r i) w)
    (C : Has (fun z : Steps l => N z.1) (Program.indexed v l)
       (fun z => H z.1 (r z.1) (window (n z.1) 0 (Echelon.axis z.2))))
    (X : Has N v x) (E : Has N v (fun i => H i (r i) (x i))) :
    Has N v (fun i => fix (l i) (H i) (r i) (x i)) := by
  refine (select (F := fun i => H i (r i)) L M P A C X E).agree fun i => ?_
  by_cases g : Function.Surjective (H i (r i) ∘ window (n := l i) (n i) 0) <;>
    simp [fix,Repair.replace,Repair.fills,g]

end Index

end PolylogExtractors.SplitState

end

/-! ## Running the two read algorithms on the input registers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

structure Widths (N : I → ℕ) (V : I → ℕ → ℕ) (p : I → Format) (h v : I → ℕ) : Prop
    extends Sizes N V p where
  r : Small N V (fun i => (p i).r)
  block : Small N V h
  prec : Small N V v

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem ix (l : I → ℕ) :
    Widths (fun z : Steps l => N z.1) (Program.indexed V l) (fun z => p z.1)
      (fun z => h z.1) (fun z => v z.1) :=
  ⟨⟨w.x.ix l,w.q.ix l,w.e.ix l,w.d.ix l,w.m.ix l,w.a.ix l⟩,
    w.r.ix l,w.block.ix l,w.prec.ix l⟩

theorem early {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).q}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).early (s i) (x i)) :=
  a.early.call (i := fun i => (b i).shortRequest) w.q ((Small.const 3).mul w.block)
    (w.prec.add (.const 7)) w.r (z := s) (u := x) t u

theorem late {j : I → ℕ} (J : Small N V j) (l : ∀ i, j i ≤ (p i).M)
    {s : (i : I) → Word ((p i).r/2)} {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).late (j i) (l i) (s i) (x i)) :=
  (a.late.call (i := fun i => (b i).longRequest (j i) (l i)) (w.x.add w.q)
    (J.add ((Small.const 8).mul (w.prec.add (.const 7))))
    (w.prec.add (.const 7)) (z := s) (u := x) t u).extract J (.const 0)

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## Evaluating the corrected short read and the uncorrected long read -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem short {s : (i : I) → Word (p i).d} {x : (i : I) → Word (p i).q}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).T (s i) (x i)) := by
  let q := fun i => (p i).q
  have g : ∀ i, 0 < q i := by
    intro i
    have := (b i).entropy
    have := (b i).wide
    dsimp [q]
    omega
  have y := Program.oneHot (w.q.ix q) (a := fun z => z.2) w.q.index
  apply selected w.q w.r g (fun i => (b i).early) s (fun i => (b i).early_ok.1 _) _
    u (w.early b t u)
  exact (w.ix q).early (fun z => b z.1) (Program.ix t q) (y.extract (w.q.ix q) (.const 0))

theorem raw {s : (i : I) → Word (p i).r}
    {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).raw (s i) (x i)) := by
  have R := w.r.div (.const 2)
  have key := Program.extract t (R.add R) (.const 0)
  have J := (Small.const 3).mul w.block
  have front := w.late b J (fun i => (b i).first) (key.extract R (.const 0)) u
  have back := w.late b (w.M.sub J) (fun _ => Nat.sub_le _ _) (key.extract R R) u
  exact ((Program.concat front back J).extract w.M (.const 0))

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## Computing long answers and their columns with rank correction -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Index
open JointCells Readout
variable {A : ℕ} {a : Kit A} {I : Type} {p : I → Format} {N h v : I → ℕ}
  {V : I → ℕ → ℕ}

namespace Widths
variable (w : Widths N V p h v) (b : ∀ i, Valid a (p i) (h i) (v i))
include w

theorem corrected {s : (i : I) → Word (p i).r}
    {x : (i : I) → Word ((p i).x+(p i).q)}
    (t : Has N V s) (u : Has N V x) : Has N V (fun i => (b i).longRead (s i) (x i)) := by
  let l := fun i => (p i).x
  have y := Program.oneHot (w.x.ix l) (a := fun z => z.2) w.x.index
  apply selected w.x w.M (fun i => (p i).head) (fun i => (b i).raw) s
    (fun i => (b i).raw_ok.1 _) _ u (w.raw b t u)
  exact (w.ix l).raw (fun z => b z.1) (Program.ix t l)
    (y.extract ((w.x.add w.q).ix l) (.const 0))

theorem long {s : (i : I) → Word (p i).r} {x : (i : I) → Word (p i).x}
    {u : (i : I) → Word (p i).q} (t : Has N V s) (X : Has N V x) (U : Has N V u) :
    Has N V (fun i => (b i).H (s i) (x i,u i)) :=
  w.corrected b t (Program.concat X U w.x)

theorem columns {s : (i : I) → Word (p i).r} (t : Has N V s) :
    Has (fun z : Steps (fun i => (p i).x) => N z.1)
      (Program.indexed V (fun i => (p i).x))
      (fun z => (b z.1).H (s z.1) (Echelon.axis z.2,0)) := by
  let l := fun i => (p i).x
  have y := Program.oneHot (w.x.ix l) (a := fun z => z.2) w.x.index
  exact (w.ix l).long (fun z => b z.1) (Program.ix t l) y
    ((Program.const 0).agree fun _ => by simp [number])

end Widths
end Index

end PolylogExtractors.SplitState

end

/-! ## The numerical words in the layout -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Format
variable {p : Format} {n m f : ℕ} (u : n = p.n) (v : m+f = p.m)

theorem read_state (X : Word n) :
    number (p.stateBits ((p.layout u v).state X)) = number X := by
  change number (p.stateBits (p.stateBits.symm (warp u X))) = _
  rw [Equiv.apply_symm_apply]
  exact Strip.relabel_value u X

theorem print_state (X : p.State) :
    number ((p.layout u v).state.symm X) = number (p.stateBits X) :=
  Strip.relabel_value u.symm (p.stateBits X)

theorem read_front (a : Word m) (b : Word f) :
    number ((p.layout u v).message (a,b)) = number (Fin.append a b) :=
  Strip.relabel_value v (Fin.append a b)

theorem read_tape (w : Word (f+p.length)) :
    number (Fin.append ((p.layout u v).tape w).1
      (p.tapeBits ((p.layout u v).tape w).2)) = number w := by
  let e := (Fin.appendEquiv f p.length (α := ZMod 2))
  change number (Fin.append (e.symm w).1 (p.tapeBits (p.tapeBits.symm (e.symm w).2))) = _
  rw [Equiv.apply_symm_apply]
  exact congrArg number (e.apply_symm_apply w)

theorem first_message : (p.layout u v).recover = window m 0 := by
  funext x
  obtain ⟨⟨a,b⟩,rfl⟩ := (p.layout u v).message.surjective x
  rw [Layout.recover,Equiv.symm_apply_apply,Window.as_word,read_front]
  exact (Lengths.appended a b).symm.trans (Window.as_word (Fin.append a b) m 0)

end Format

end PolylogExtractors.SplitState

end

/-! ## Uniform programs for encoder and decoder from the local operations -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {I : Type} {n : I → ℕ} {v : I → ℕ → ℕ} {p : I → Format}
  {B : (i : I) → Machine (p i)}

namespace Gates
variable {m f : I → ℕ}
  (u : ∀ i, n i = (p i).n) (w : ∀ i, m i + f i = (p i).m)
  (g : Gates n v B)
include u w g

theorem read {X : (i : I) → Word (n i)} (x : Has n v X) :
    HasState n v (fun i => ((p i).layout (u i) (w i)).state (X i)) :=
  g.toSizes.pieces (Program.agree x fun i => (Format.read_state (u i) (w i) (X i)).symm)

theorem decoder {X Y : (i : I) → Word (n i)}
    (x : Has n v X) (y : Has n v Y) (l : Small n v m) :
    Program n v (fun i => answer (((p i).layout (u i) (w i)).decode (B i) (X i,Y i))) := by
  refine (g.shorten (read u w g x) (read u w g y) l).agree fun i => ?_
  rw [Layout.decode,Format.first_message]

theorem encoder {z : (i : I) → Word (m i)} {r : (i : I) → Word (f i+(p i).length)}
    (a : Has n v z) (b : Has n v r) (l : Small n v m) (t : Small n v f) :
    Program n v (fun i => pack (((p i).layout (u i) (w i)).encode (B i) (z i) (r i))) := by
  let L i := (p i).layout (u i) (w i)
  let R i := (L i).tape (r i)
  have d : Has n v (fun i => Fin.append (R i).1 ((p i).tapeBits (R i).2)) :=
    Program.agree b fun i => (Format.read_tape (u i) (w i) (r i)).symm
  obtain ⟨j,k⟩ := Sizes.divide d t g.L
  have hz : Has n v (fun i => (L i).message (z i,(R i).1)) :=
    (Program.concat a j l).agree fun i => (Format.read_front (u i) (w i) (z i) (R i).1).symm
  obtain ⟨x,y,h,e⟩ := g.toSizes.random k
  have P := g.toSizes.together x
  have Q := g.toSizes.together (g.placed hz x y h e)
  refine (Program.add P (g.N.shift.mul Q)).agree fun i => ?_
  simp only [pack,Layout.encode,Machine.make,Format.print_state,u i]
  rfl

end Gates

end PolylogExtractors.SplitState

end

/-! ## All local programs from the supplied pair map and check -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Salt
open Tower
variable {I : Type} {N j h v : I → ℕ} {V : I → ℕ → ℕ} {p : I → Format}
    {G : (i : I) → Kit (p i)} {Φ : (i : I) → Check (p i)} {A : ℕ} {a : JointCells.Kit A}

theorem gates (w : Index.Widths N V p h v) (d : Circuit N V j G Φ)
    (c : ∀ i, (p i).e = deg (j i)) (b : ∀ i, Index.Valid a (p i) (h i) (v i)) :
    Gates N V (fun i => build (c i) (G i) (b i) (Φ i)) where
  toSizes := w.toSizes
  short := w.short b
  long := w.long b
  columns := w.columns b
  check := d.tag
  key x y := Program.extract (d.direct c x y) w.d (.const 0)
  pad := d.invert c

end Salt

end PolylogExtractors.SplitState

end

/-! ## The size calculations used by both code programs -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {I : Type} {N : I → ℕ} {V : I → ℕ → ℕ} {p : I → Params}
    {A : ℕ} {kit : Kit A}

structure File (N : I → ℕ) (V : I → ℕ → ℕ) (p : I → Params) : Prop where
  n : Small N V (fun i => (p i).n)
  payload : Small N V (fun i => (p i).m)
  send : Small N V (fun i => (p i).ℓ)
  error : Small N V (fun i => (p i).b)

namespace File
variable (z : File N V p) (w : ∀ i, Room A (cost kit) (p i))
include z

theorem width : Small N V (fun i => h (p i)) :=
  (z.n.sub (z.payload.add z.send)).div (.const 100)

theorem prec : Small N V (fun i => v (p i)) :=
  z.error.add z.n.scale

theorem short : Small N V (fun i => d (p i)) :=
  (Small.const (2^150)).mul (z.prec.add (.const 7))

theorem tag : Small N V (fun i => a (p i)) := (Small.const 8).mul z.short

theorem field : Small N V (fun i => Tower.q (j (p i))) := z.tag.qLevel

theorem block : Small N V (fun i => q (p i)) := z.send.add ((Small.const 24).mul z.width)

theorem all : Index.Widths N V (fun i => format (w i)) (fun i => h (p i)) (fun i => v (p i)) :=
  ⟨⟨z.n.sub (z.block.add z.field.degree),z.block,z.field.degree,z.short,
    z.payload.add ((Small.const 4).mul z.width),z.tag⟩,
    (Small.const 2).mul (((Small.const kit.C).mul (z.prec.add (.const 7))).mul
      (ratio_program (z.prec.add (.const 7)) z.n)),z.width,z.prec⟩

theorem tapes : Small N V (fun i => 4*h (p i)+(format (w i)).length) :=
  ((Small.const 4).mul z.width).add (z.all w).L

end File
end Spec

end PolylogExtractors.SplitState

end
