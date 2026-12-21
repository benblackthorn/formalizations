module

public import PEStaggerResidual

public section
noncomputable section

/-! # Computing the length and contents of repeated reads -/

section

namespace PolylogExtractors.Readout.Stream

variable {X : Type} {n s k i m V : X → ℕ} {v : X → ℕ → ℕ}

private theorem key_prog {j : X → ℕ} (S : Program n v s) (K : Program n v k)
    (J : Program n v j) : Program n v (fun x => key (s x) (k x) (j x)) := by
  have rest := K.sub J
  exact ((Program.const 60).mul S).chooseLT rest (rest.div (.const 2)) (.const 0)

/-- Count the bits written so far using only the previous count and the parameters. -/
theorem got_prog (S : Small n v s) (K : Small n v k) (I : Small n v i) :
    Program n v (fun x => got (s x) (k x) (i x)) := by
  let st := fun x => got (s x) (k x)
  have space : Program.Space n i st := .poly K.b fun _ _ _ => got_le _ _ _
  refine .loop st I.p I.b (.const 0) space ?_
  have prev := Program.state (v := v) space
  have t := key_prog (S.p.up i st) (K.p.up i st) prev
  exact (prev.add (t.div (.const 10))).agree fun _ => (got.eq_2 _ _ _).symm

private theorem in_prefix {d b l a : ℕ} (h : b + d ≤ l) (r : Word a) :
    window d b (window l 0 r) = window d b r := by
  funext j
  rw [window, digit, dite_eq_left (show b + j.val < l by omega)]
  simp only [window, zero_add]

private theorem next_value {s m a : ℕ} (v k j : ℕ)
    (E : (t : ℕ) → Word s → Word m → Word (t/10)) (r : Word a) (x : Word m) :
    number (gather v k E (j+1) (window ((j+1)*s) 0 r) x) =
      number (gather v k E j (window (j*s) 0 r) x) +
        2^got v k j * number (E (key v k (got v k j)) (window s (j*s) r) x) := by
  rw [gather]
  dsimp only
  rw [in_prefix (by rw [zero_add, Nat.succ_mul]), extend,
    in_prefix (by omega), in_prefix le_rfl]
  exact Strip.concat _ _

/-- Evaluate each scheduled block and append it to the accumulator. -/
theorem gather_prog
    {E : (a : X) → (t : ℕ) → Word (s a) → Word (m a) → Word (t/10)}
    {r : (a : X) → Word (i a * s a)} {x : (a : X) → Word (m a)}
    (B : Small n v V) (S : Small n v s) (K : Small n v k) (I : Small n v i)
    (R : Program n v (fun a => number (r a))) (D : Program n v (fun a => number (x a)))
    (eval : ∀ (t : Steps i → ℕ) (u : (z : Steps i) → Word (s z.1)),
      Small (fun z => n z.1) (Program.indexed v i) t →
      Program (fun z => n z.1) (Program.indexed v i) (fun z => number (u z)) →
      Program (fun z => n z.1) (Program.indexed v i) (fun z => number (x z.1)) →
      Program (fun z => n z.1) (Program.indexed v i)
        (fun z => number (E z.1 (t z) (u z) (x z.1)))) :
    Program n v (fun a => number (gather (V a) (k a) (E a) (i a) (r a) (x a))) := by
  let st := fun a j => number (gather (V a) (k a) (E a) j (window (j*s a) 0 (r a)) (x a))
  have space : Program.Space n i st :=
    .width K.b fun _ _ _ => (Place.number_bound _).trans_le
      (Nat.pow_le_pow_right (by decide) (got_le _ _ _))
  have done : ∀ a, window (i a * s a) 0 (r a) = r a := by
    intro a
    funext j
    rw [window, zero_add, Window.get]
  refine Program.agree (f := fun a => st a (i a)) ?_ fun a => by simp only [st, done]
  refine .loop st I.p I.b ?_ space ?_
  · exact (Program.const 0).agree fun a => by simp [st, gather, number]
  have len : Small (fun z : Steps i => n z.1) (Program.indexed v i)
      (fun z => got (V z.1) (k z.1) z.2.val) :=
    ⟨got_prog (B.ix i) (K.ix i) I.index, (K.ix i).b.of_le fun _ => got_le _ _ _⟩
  let q := fun z : Steps i => key (V z.1) (k z.1) (got (V z.1) (k z.1) z.2.val)
  have Q : Program (fun z => n z.1) (Program.indexed v i) q :=
    key_prog (B.p.ix i) (K.p.ix i) len.p
  have T : Small (fun z => n z.1) (Program.indexed v i) q :=
    ⟨Q, (K.ix i).b.of_le fun _ => key_le _ _ _⟩
  let u := fun z : Steps i => window (s z.1) (z.2.val * s z.1) (r z.1)
  have seed := (R.ix i).extract (S.ix i) (I.index.mul (S.ix i))
  have block := eval q u T seed (D.ix i)
  exact ((Program.state space).add ((len.shift.mul block).inLoop st)).agree fun z =>
    (next_value (V z.1) (k z.1) z.2.val (E z.1) (r z.1) (x z.1)).symm

end PolylogExtractors.Readout.Stream

end

/-! ## Register programs for the long read with one independent seed per block -/

section

namespace PolylogExtractors.Readout.Stream

open Tower

variable {X : Type} {m : X → ℕ} {f : X → ℕ → ℕ} {z : X → Data}

structure Input (m : X → ℕ) (f : X → ℕ → ℕ) (z : X → Data) : Prop where
  dim : Small m f (fun x => (z x).val.n)
  cap : Small m f (fun x => (z x).val.k)
  err : Small m f (fun x => (z x).val.u)

namespace Input

theorem supplied (z : X → Data) (v : X → ℕ → ℕ)
    (hn : ∀ x, v x 0 = (z x).val.n) (hk : ∀ x, v x 1 = (z x).val.k)
    (hu : ∀ x, v x 2 = (z x).val.u) :
    Input (fun x => (z x).val.n) v z := by
  have b := Bounded.self fun x => (z x).val.n
  refine ⟨.reg 0 hn b, .reg 1 hk (b.of_le fun x => (z x).val.hk),
    .reg 2 hu (b.of_le fun x => ?_)⟩
  have := (z x).property.2.trans (z x).val.hk
  omega

theorem cfg (h : Input m f z) : DepthProgram m f (fun x => plan (z x)) :=
  sized_prog (fun x => by have := (z x).property.1; omega) h.dim ((Small.const 2).mul h.err)
    h.err h.cap

theorem num (h : Input m f z) : Small m f (fun x => count (z x)) :=
  (Small.const 64).mul h.cfg.D

theorem used (h : Input m f z) : Small m f (fun x => spent (z x)) :=
  ⟨got_prog h.err h.cap h.num, h.cap.b.of_le fun _ => got_le _ _ _⟩

theorem tail (h : Input m f z) : Small m f (fun x => rest (z x)) :=
  h.cap.sub h.used

theorem lastQ (h : Input m f z) : Small m f (fun x => q (level (arg (z x)))) :=
  (h.tail.add ((Small.const 10).mul h.err)).qLevel

theorem rightBits (h : Input m f z) : Small m f (fun x => right (z x)) :=
  h.lastQ.degree.add h.lastQ.degree

end Input
end PolylogExtractors.Readout.Stream

end

/-! ## Program for the repeated read with independent fixed-width seeds -/

section

namespace PolylogExtractors.Stagger
open Readout Readout.Stream Tower

variable {A : Kernel} {X : Type} {m : X → ℕ} {f : X → ℕ → ℕ} {z : X → Data}

theorem blockSeed_small (h : Input m f z) : Small m f (fun x => blockSeed (z x)) :=
  seed_small ((Small.const 2).mul h.err)

theorem prefixSeed_small (h : Input m f z) : Small m f (fun x => prefixSeed (z x)) :=
  h.num.mul (blockSeed_small h)

theorem totalSeed_small (h : Input m f z) : Small m f (fun x => totalSeed (z x)) :=
  (prefixSeed_small h).add h.rightBits

theorem repeat_program {r : (x : X) → Word (prefixSeed (z x))}
    {w : (x : X) → Word (z x).val.n} (a : Runs A)
    (h : Input m f z) (hr : Program m f (fun x => number (r x)))
    (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (repeatRead A (z x) (r x) (w x))) := by
  let i := fun x => count (z x)
  exact gather_prog (E := fun x t => A (z x).val.n (2*(z x).val.u) (t/10)) (r := r) (x := w)
    h.err (blockSeed_small h) h.cap h.num hr hw fun _ u ht hu hx =>
      a (r := u) (w := fun t => w t.1) (h.dim.ix i) (((Small.const 2).mul h.err).ix i)
        (ht.div (.const 10)) hu hx

theorem remaining_program {r : (x : X) → Word (totalSeed (z x))}
    {w : (x : X) → Word (z x).val.n} (a : Runs A)
    (h : Input m f z) (hr : Program m f (fun x => number (r x)))
    (hw : Program m f (fun x => number (w x))) :
    Program m f (fun x => number (remaining A (z x) (r x) (w x))) := by
  let u := fun x => window (prefixSeed (z x)) 0 (r x)
  let b := fun x => window (right (z x)) (prefixSeed (z x)) (r x)
  have hu := repeat_program (r := u) (w := w) a h (hr.extract (prefixSeed_small h) (.const 0)) hw
  have hb := Program.leaf (j := fun x => level (arg (z x))) (r := b) (y := w)
    h.lastQ (h.tail.sub ((Small.const 8).mul h.err)) h.dim
    (hr.extract h.rightBits (prefixSeed_small h)) hw
  have ub := Program.concat (x := fun x => repeatRead A (z x) (u x) (w x))
    (y := fun x => finish (z x) (b x) (w x)) hu hb h.used
  exact ub.extract (h.cap.sub ((Small.const 8).mul h.err)) (.const 0)

private theorem eval_remaining (a : Runs A) :
    Program (fun x : (i : Data) × Word (totalSeed i) × Word i.val.n => x.1.val.n)
      (fun x => registers (x.1.val.args ++ [number x.2.1,number x.2.2]))
      (fun x => number (remaining A x.1 x.2.1 x.2.2)) := by
  let Y := (i : Data) × Word (totalSeed i) × Word i.val.n
  let dim := fun x : Y => x.1.val.n
  let v := fun x : Y => registers (x.1.val.args ++ [number x.2.1,number x.2.2])
  have h := Input.supplied (fun x : Y => x.1) v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hr : Program dim v (fun x => number x.2.1) :=
    Program.reg 3 (fun _ => rfl) ((totalSeed_small h).b.word fun x => x.2.1)
  have hw : Program dim v (fun x => number x.2.2) :=
    Program.reg 4 (fun _ => rfl) (h.dim.b.word fun x => x.2.2)
  exact remaining_program (r := fun x : Y => x.2.1) (w := fun x : Y => x.2.2) a h hr hw

theorem explicit_remaining (a : Works A) :
    ExplicitRead (fun i : Data => i.val) (fun i => i.val.k-8*i.val.u)
      (fun i => 2^158 * i.val.u * readRatio i.val.u i.val.k) (fun i => i.val.args) := by
  refine ⟨totalSeed, totalSeed_le, ?_, remaining A,
    fun z => ⟨remaining_add a z, remaining_sound a z⟩, eval_remaining a.runs⟩
  exact (totalSeed_small (Input.supplied (fun i : Data => i) (fun i => registers i.val.args)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))).p

end PolylogExtractors.Stagger

end

/-! ## The first length bound, including the seed and evaluation programs -/

section

namespace PolylogExtractors.Readout

abbrev FirstCase := Comparison.Request

end PolylogExtractors.Readout

end

/-! ## Both explicit read interfaces from a single long-output kernel -/

section

namespace PolylogExtractors.Stagger
open Readout

variable {A : Kernel}

private theorem inputs {X : Type} {f : X → ℕ → ℕ} (i : X → FirstCase)
    (hn : ∀ x, f x 0 = (i x).val.1.n)
    (hu : ∀ x, f x 2 = (i x).val.1.u)
    (hj : ∀ x, f x 3 = (i x).val.2) :
    let m := fun x => (i x).val.1.n
    Small m f m ∧ Small m f (fun x => (i x).val.1.u) ∧ Small m f (fun x => (i x).val.2) := by
  let m := fun x => (i x).val.1.n
  have b := Bounded.self m
  have h (x : X) := ((i x).property.2).trans (i x).val.1.hk
  exact ⟨.reg 0 hn b, .reg 2 hu (b.of_le fun x => by have := h x; dsimp [m]; omega),
    .reg 3 hj (b.of_le fun x => by have := h x; dsimp [m]; omega)⟩

private theorem eval_first (a : Runs A) :
    Program (fun x : (i : FirstCase) × Word (seed i.val.1.u) × Word i.val.1.n => x.1.val.1.n)
      (fun x => registers ((x.1.val.1.args ++ [x.1.val.2]) ++ [number x.2.1,number x.2.2]))
      (fun x => number (A x.1.val.1.n x.1.val.1.u x.1.val.2 x.2.1 x.2.2)) := by
  let X := (i : FirstCase) × Word (seed i.val.1.u) × Word i.val.1.n
  let m := fun x : X => x.1.val.1.n
  let f := fun x : X => registers ((x.1.val.1.args ++ [x.1.val.2]) ++
    [number x.2.1,number x.2.2])
  obtain ⟨n,v,j⟩ := inputs (f := f) (fun x : X => x.1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hr : Program m f (fun x => number x.2.1) :=
    Program.reg 4 (fun _ => rfl) ((seed_small v).b.word fun x => x.2.1)
  have hw : Program m f (fun x => number x.2.2) :=
    Program.reg 5 (fun _ => rfl) (n.b.word fun x => x.2.2)
  exact a (r := fun x : X => x.2.1) (w := fun x : X => x.2.2) n v j hr hw

theorem explicit_first (a : Works A) :
    ExplicitRead (fun i : FirstCase => i.val.1) (fun i => i.val.2)
      (fun i => 2^150 * i.val.1.u) (fun i => i.val.1.args ++ [i.val.2]) := by
  refine ⟨fun i => seed i.val.1.u, fun _ => le_rfl, ?_,
    fun i => A i.val.1.n i.val.1.u i.val.2, ?_, eval_first a.runs⟩
  · have h := inputs (f := fun i => registers (i.val.1.args ++ [i.val.2]))
      (fun i : FirstCase => i) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact (seed_small h.2.1).p
  · intro i
    exact ⟨a.linear _ _ _, a.accurate i.property.1 i.property.2 i.val.1.hk trivial⟩

theorem reads_of_kernel (a : Works A) : StaggeredReads :=
  ⟨2^158, by decide, explicit_first a, explicit_remaining a⟩

theorem reads_of_long (run : Runs A) (lin : Linear A)
    (acc : Accurate A (fun v j => 2^144*v < j)) : StaggeredReads :=
  reads_of_kernel (combine_works run lin acc)

end PolylogExtractors.Stagger

end

/-! ## Integer sizes for the table and its folded input -/

section

namespace PolylogExtractors.Stagger
open Tower

/-- At most one extra column. -/
@[expose] def columns (v j : ℕ) := j/(rowCount v*128)+1

/-- Coarse intervals span a power of two between half the column count
and the whole column count on the long branch. -/
@[expose] def offsetBits (v j : ℕ) := Nat.clog 2 (columns v j)-13

@[expose] def cells (v j : ℕ) := volume (rowCount v) (offsetBits v j) (columns v j)
@[expose] def threshold (v j : ℕ) := cells v j - cells v j / 2^64
@[expose] def fieldIndex (v : ℕ) := level (2^71*v)
@[expose] def fieldBits (v : ℕ) := deg (fieldIndex v)
@[expose] def foldStride (v : ℕ) := fieldBits v - 16*v
@[expose] def foldCount (v j : ℕ) := cells v j / fieldBits v + 1

variable {n v j k : ℕ}

/-- The arithmetic hypotheses of the long branch. -/
structure Range (n v j k : ℕ) : Prop where
  width : scale n ≤ v
  long : 2^144 * v < j
  cap : 10*j ≤ k
  dim : k ≤ n

namespace Range

variable (h : Range n v j k)
include h

theorem precision : 20 ≤ v := by have := h.width; unfold scale at this; omega
theorem vpos : 0 < v := lt_of_lt_of_le (by decide) h.precision
theorem rpos : 0 < rowCount v := Nat.mul_pos (by decide) h.vpos
theorem jpos : 0 < j := lt_of_le_of_lt (Nat.zero_le _) h.long

theorem column_width : j < columns v j * (rowCount v*128) ∧
    columns v j * (rowCount v*128) ≤ j+rowCount v*128 := by
  have hr := h.rpos
  have a := Nat.div_add_mod j (rowCount v*128)
  have b := Nat.mod_lt j (by omega : 0 < rowCount v*128)
  rw [columns, Nat.succ_mul, mul_comm (j / _)]
  omega

theorem column_cap : columns v j ≤ n := by
  have b := Nat.div_le_self j (rowCount v*128)
  unfold columns
  have := h.cap
  have := h.dim
  have := h.jpos
  omega

theorem column_many : 2^48 < columns v j := by
  by_contra! e
  have a := h.column_width.1.trans_le (Nat.mul_le_mul_right _ e)
  unfold rowCount at a
  have := h.long
  omega

end Range
end PolylogExtractors.Stagger

end
