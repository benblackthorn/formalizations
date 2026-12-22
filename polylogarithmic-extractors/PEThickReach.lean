module

public import PEStaggerLong
public import PEStaggerSampler
import PEStaggerLongBound

public section
noncomputable section

/-! # Evaluating a grid entry using three natural-number coordinates -/

section

namespace PolylogExtractors.Grid

variable {X : Type} {n a i j : X → ℕ} {v : X → ℕ → ℕ}
  {x y : X → ℕ × ℕ × ℕ}

/-- Programs for each coordinate of a triple. -/
structure TripleProgram (n : X → ℕ) (v : X → ℕ → ℕ) (z : X → ℕ × ℕ × ℕ) : Prop where
  first : Program n v (fun t => (z t).1)
  second : Program n v (fun t => (z t).2.1)
  third : Program n v (fun t => (z t).2.2)

namespace TripleProgram

theorem coords (h : Program n v a) (p : Program n v i) :
    TripleProgram n v (fun t => blockCoord (a t) (i t)) :=
  ⟨p.mod h, (p.div h).mod h, ((p.div h).div h).mod h⟩

theorem test (p : TripleProgram n v x) (q : TripleProgram n v y) :
    Program n v (fun t => (decide (x t = y t)).toNat) := by
  apply (p.first.chooseEQ q.first (p.second.chooseEQ q.second
    (p.third.chooseEQ q.third (.const 1) (.const 0)) (.const 0)) (.const 0)).agree
  intro t
  by_cases h₁ : (x t).1 = (y t).1 <;> by_cases h₂ : (x t).2.1 = (y t).2.1 <;>
    by_cases h₃ : (x t).2.2 = (y t).2.2 <;> simp [Prod.ext_iff, h₁, h₂, h₃]

theorem pack (p : TripleProgram n v y) (h : Program n v a) (c : GridCarry) :
    TripleProgram n v (fun t => gridPack (a t) (y t) c) :=
  ⟨p.first.add (h.mul (.const c.1.val)), p.second.add (h.mul (.const c.2.1.val)),
    p.third.add (h.mul (.const c.2.2.val))⟩

private theorem lifted (h : Program n v a) (p : Program n v i) (q : Program n v j) (k : Fin 7) :
    Program n v (fun t => liftedCoord (a t) (i t) (j t) k) :=
  (q.add ((Program.const k.val).mul p)).add ((Program.const 3).mul (h.sub p))

theorem raw (p : TripleProgram n v x) (h : Program n v a) (m : GridMove) :
    TripleProgram n v (fun t => gridRaw (a t) m (x t)) := by
  have b := (Program.const 3).mul h
  rcases m with j | ⟨axis, pos, k⟩
  · by_cases h₀ : j.val = 0
    · simp only [gridRaw, ite_eq_left h₀]
      exact ⟨(p.first.add b).add (.const 1), p.second.add b, p.third.add b⟩
    by_cases h₁ : j.val = 1
    · simp only [gridRaw, ite_eq_right h₀, ite_eq_left h₁]
      exact ⟨p.first.add b, (p.second.add b).add (.const 1), p.third.add b⟩
    · simp only [gridRaw, ite_eq_right h₀, ite_eq_right h₁]
      exact ⟨p.first.add b, p.second.add b, (p.third.add b).add (.const 1)⟩
  · cases axis
    · exact ⟨lifted h p.second p.first (signDigit pos), p.second.add b,
        lifted h p.second p.third k⟩
    · exact ⟨p.first.add b, lifted h p.first p.second (signDigit pos),
        lifted h p.first p.third k⟩

end TripleProgram

theorem gridEntry_program (h : Program n v a) (p : TripleProgram n v y)
    (q : TripleProgram n v x) (l : GridLabel) :
    Program n v (fun t => (gridEntry (a t) l (y t) (x t)).toNat) := by
  rcases l with _ | ⟨m, c⟩
  · exact q.test p
  · exact (q.raw h m).test (p.pack h c)

end PolylogExtractors.Grid

end

/-! ## A bounded search for the side length and a fixed finite list of entry algorithms -/

section

namespace PolylogExtractors.Grid

variable {X : Type} {n w : X → ℕ} {v : X → ℕ → ℕ}

/-- The state after j steps is the largest admissible side tested so far. -/
theorem blockSide_program (h : Small n v w) : Program n v (fun x => blockSide (w x)) := by
  let st := fun x j => Nat.findGreatest (fun a => a ^ 3 ≤ w x) j
  have s : Program.Space n w st := Program.Space.poly h.b fun x j hj =>
    (Nat.findGreatest_le (P := fun a => a ^ 3 ≤ w x) j).trans hj
  refine Program.loop st h.p h.b (.const 0) s ?_
  have pj := (h.step st).p.add (.const 1)
  exact (pj.power 3).chooseLE (h.p.up w st) pj (Program.state s)

/-- A fixed finite table of programs can be selected by a computed index. -/
theorem program_at_index {d : ℕ} {p : X → Fin d}
    (hp : Program n v (fun x => (p x).val)) (F : Fin d → X → ℕ)
    (hF : ∀ i, Program n v (F i)) : Program n v (fun x => F (p x) x) := by
  have aux (s : Finset (Fin d)) :
      Program n v (fun x => if p x ∈ s then F (p x) x else 0) := by
    induction s using Finset.induction_on with
    | empty => exact (Program.const 0).agree fun _ => by simp
    | @insert i s _ ih =>
      apply (hp.chooseEQ (.const i.val) (hF i) ih).agree
      intro x
      by_cases he : p x = i <;> simp [Fin.val_inj, he]
  simpa only [Finset.mem_univ, ite_true] using aux Finset.univ

end PolylogExtractors.Grid

end

/-! ## Register programs for one cube step -/

section

namespace PolylogExtractors.Stagger.Walk

open Grid

/-- An update on a cube, with b bits of randomness. -/
abbrev Update (b : ℕ) := (a : ℕ) → Word b → Cube a → Cube a

/-- For positive `Small` side lengths, programs for the coins and position yield one for the next
position. -/
@[expose] def Executes {b : ℕ} (A : Update b) : Prop :=
  ∀ {X : Type} {n a : X → ℕ} {v : X → ℕ → ℕ}
    {c : X → Word b} {p : (x : X) → Cube (a x)},
    (∀ x, 0 < a x) → Small n v a →
    Program n v (fun x => number (c x)) →
    Program n v (fun x => position (p x)) →
    Program n v (fun x => position (A (a x) (c x) (p x)))

variable {X : Type} {n a : X → ℕ} {v : X → ℕ → ℕ} {p : (x : X) → Cube (a x)}

theorem read_pos (ha : ∀ x, 0 < a x) (h : Program n v a)
    (hp : Program n v (fun x => position (p x))) :
    TripleProgram n v (fun x => gridCoord (p x)) := by
  have e (x : X) : blockCoord (a x) (position (p x)) = gridCoord (p x) := by
    let _ : NeZero (a x) := ⟨(ha x).ne'⟩
    rw [← gridCoord_blockPoint, blockPoint_position]
  simp_rw [← e]
  exact TripleProgram.coords h hp

theorem write_pos (h : Program n v a) (hp : TripleProgram n v (fun x => gridCoord (p x))) :
    Program n v (fun x => position (p x)) :=
  hp.first.add (h.mul (hp.second.add (h.mul hp.third)))

theorem fixed_step (ha : ∀ x, 0 < a x) (h : Program n v a)
    (hp : Program n v (fun x => position (p x))) (i : Coin) :
    Program n v (fun x => position (move (a x) i (p x))) := by
  rcases i with _|j
  · exact hp
  have y := (read_pos (p := p) ha h hp).raw h j
  let u := fun x => gridRaw (a x) j (gridCoord (p x))
  have e (x : X) : gridCoord (move (a x) (some j) (p x)) =
      ((u x).1 % a x, (u x).2.1 % a x, (u x).2.2 % a x) := by
    let _ : NeZero (a x) := ⟨(ha x).ne'⟩
    rw [move_agrees, ← gridRaw_mod j (p x)]
    simp only [gridCoord, ZMod.val_natCast, u]
  apply write_pos h
  simp_rw [e]
  exact ⟨y.first.mod h, y.second.mod h, y.third.mod h⟩

theorem step_executes : Executes (b := 5) (fun _ => step) := by
  intro Y m a w c p ha h hc hp
  let d := fun x => (⟨number (c x), Place.number_bound _⟩ : Fin (2^5))
  let F := fun (i : Fin (2^5)) (x : Y) =>
    position (move (a x) (coin (Place.word 5 i.val)) (p x))
  refine (program_at_index (p := d) hc F (fun i => fixed_step (p := p) ha h.p hp
    (coin (Place.word 5 i.val)))).agree fun x => ?_
  simp only [F, d, Place.word_number, step]

end PolylogExtractors.Stagger.Walk

end

/-! ## Iterating a cube update and computing a stride -/

section

namespace PolylogExtractors.Stagger.Walk
open Grid

variable {X : Type} {n a i l r : X → ℕ} {v : X → ℕ → ℕ}

theorem path_executes {b : ℕ} {A : Update b} {p : (x : X) → Cube (a x)}
    {z : (x : X) → Word (r x * b)} (u : Executes A) (ha : ∀ x, 0 < a x)
    (h : Small n v a) (hi : Small n v i) (hir : ∀ x, i x ≤ r x)
    (hz : Program n v (fun x => number (z x)))
    (hp : Program n v (fun x => position (p x))) :
    Program n v (fun x =>
      position (path (A (a x)) (Strip.unpack (z x)) (p x) (i x))) := by
  let point := fun x => path (A (a x)) (Strip.unpack (z x)) (p x)
  let st := fun x j => position (point x j)
  have s : Program.Space n i st := Program.Space.poly (h.b.pow 3) fun x j _ => by
    let _ : NeZero (a x) := ⟨(ha x).ne'⟩
    exact (position_lt (point x j)).le
  refine Program.loop st hi.p hi.b hp s ?_
  let d := fun t : Steps i => (⟨t.2.val,t.2.isLt.trans_le (hir t.1)⟩ : Fin (r t.1))
  let c := fun t : Steps i => Strip.unpack (z t.1) (d t)
  have hc : Program (fun t : Steps i => n t.1) (Program.localFile v i st)
      (fun t => number (c t)) := by
    refine ((hz.up i st).extract (.const b) ((Small.const b).mul (hi.step st))).agree
      fun t => ?_
    rw [show c t = _ from Strip.block (z t.1) (d t)]
  refine (u (p := fun t : Steps i => point t.1 t.2.val) (c := c)
    (fun t => ha t.1) (h.up i st) hc (Program.state s)).agree fun t => ?_
  exact congrArg position (path_step (A (a t.1)) (Strip.unpack (z t.1)) (p t.1) (d t)).symm

theorem stride_executes (t : ℕ) : Executes (b := t*5) (fun _ => stride t) := by
  intro Y m a w c p ha h hc hp
  exact path_executes (i := fun _ => t) (r := fun _ => t) (p := p) (z := c)
    step_executes ha h (.const t) (fun _ => le_rfl) hc hp

end PolylogExtractors.Stagger.Walk

end

/-! ## Register program for a sampled offset at a computed row -/

section

namespace PolylogExtractors.Stagger.Walk
open Grid

variable {X : Type} {n l r : X → ℕ} {v : X → ℕ → ℕ}

theorem sampler_program (t : ℕ) {d : (x : X) → Fin (r x)}
    {w : (x : X) → Word (bits (l x) t (r x))}
    (hl : Small n v l) (ha : Bounded n (fun x => 2 ^ l x)) (hr : Small n v r)
    (hd : Small n v (fun x => (d x).val))
    (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => (sample (l x) t (r x) (w x) (d x)).val) := by
  let m := fun x => 2 ^ l x
  let p := fun x => start (l x) (window (l x * 3) 0 (w x))
  let z := fun x => window (r x * (t*5)) (l x * 3) (w x)
  have hm : Small n v m := ⟨hl.shift,ha⟩
  have hpos (x : X) : 0 < m x := pow_pos (by decide) _
  have hp : Program n v (fun x => position (p x)) := by
    refine (hw.extract (hl.mul (.const 3)) (.const 0)).agree fun x => ?_
    let u := window (l x * 3) 0 (w x)
    have hu : number u < (2 ^ l x)^3 := by rw [← pow_mul]; exact Place.number_bound u
    have e := position_blockPoint (a := 2 ^ l x) (number u)
    rw [Nat.div_eq_of_lt hu, mul_zero, add_zero] at e
    exact e.symm
  have hz : Program n v (fun x => number (z x)) :=
    hw.extract (hr.mul (.const (t*5))) (hl.mul (.const 3))
  have h := path_executes (b := t*5) (A := fun _ => stride t) (i := fun x => (d x).val)
    (r := r) (a := m) (p := p) (z := z) (stride_executes t) hpos hm hd
    (fun x => (d x).isLt.le) hz hp
  exact (read_pos (p := fun x => path (stride t) (Strip.unpack (z x)) (p x) (d x).val)
    hpos hm.p h).first

end PolylogExtractors.Stagger.Walk

end

/-! ## The cube walk supplies the required sampler -/

section

namespace PolylogExtractors.Stagger

/-- Fine offsets from the walk's first coordinate sampled every 2^60 steps. -/
def offsets : Picker travel := fun l r => Walk.sample l (2^60) r

theorem offsets_good : GoodOffsets offsets := by
  intro l v hl hv
  have hp : 2 ≤ 2^l := le_trans (by decide : 2 ≤ 2^36)
    (Nat.pow_le_pow_right (by decide) hl)
  have hr : rowCount v = 2^39*v+2^39*v := by unfold rowCount; omega
  have hb : 256*v+6 ≤ 2^39*v := by omega
  intro U hu
  exact (Walk.sampler hp le_rfl hr U hu).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb))

theorem offsets_program : ComputesOffsets offsets := by
  intro X n l r f z i hl ha hr hi hz
  exact Walk.sampler_program (2^60) (w := z) (d := i) hl ha.b hr hi hz

end PolylogExtractors.Stagger

end

/-! ## Short linear reads from a sampled staggered table -/

section

namespace PolylogExtractors
open Stagger

/-- Both instances of the short-read lemma, with the seed retained. -/
theorem staggered_reads : StaggeredReads :=
  reads_of_long (long_runs offsets_program) (long_linear offsets) (long_accurate offsets_good)

end PolylogExtractors

end

/-! ## The cell theorem from the weighted short seed, on both rate alternatives -/

section

namespace PolylogExtractors.JointCells

theorem construction_of {A : ℕ} (ha : 1 ≤ A) (seed : JointSeed A)
    (reads : StaggeredReads) : Construction A := by
  obtain ⟨a⟩ := kit_of seed reads
  obtain ⟨B,hB,adm⟩ := domain a ha
  refine ⟨B,hB,?_⟩
  intro m
  refine ⟨fun i => (adm i).output m,fun i => (adm i).works m,?_⟩
  exact program (X := Calls (fun i : Domain A B => i.val.n)) (fun z => z.1.val)
    (fun z => adm z.1) (fun z => z.2.1) (fun z => z.2.2) m

theorem construction {A : ℕ} (ha : 1 ≤ A) (seed : JointSeed A) : Construction A :=
  construction_of ha seed staggered_reads

end PolylogExtractors.JointCells

end

/-! ## Comparisons on collections of frequencies -/

section

open Classical

namespace PolylogExtractors.Thick
open Finset

/-- The dimension of the image in the dual of the second coordinate space. -/
@[expose] def rank {s t : ℕ} (B : Word s →ₗ[ZMod 2] Word t →ₗ[ZMod 2] ZMod 2) :=
  Module.finrank (ZMod 2) (LinearMap.range B)

/-- Walsh coefficients are normalized by the size of the full cube. -/
@[expose] def hat {n : ℕ} (f : Word n → ℝ) (ξ : Word n) :=
  avg fun z => f z * phase ξ z

/-- A subadditive cost on the binary group that vanishes at zero. -/
@[expose] def Triangle {n : ℕ} (g : Word n → ℕ) : Prop :=
  g 0 = 0 ∧ ∀ x y, g (x+y) ≤ g x + g y

end PolylogExtractors.Thick

end

/-! ## Surjectivity by transposition and projection onto a word block -/

section

namespace PolylogExtractors.Thick

variable {n m a b : ℕ}

/-- The binary coordinate pairing identifies a map with its double transpose. -/
theorem transpose_transpose (D : Word n →ₗ[ZMod 2] Word m) :
    Flat.transpose (Flat.transpose D) = D := by
  have swap (u v : Word n) : Flat.linear u v = Flat.linear v u := by
    simp [Flat.eval_linear, mul_comm]
  apply LinearMap.ext
  intro x
  funext i
  change Flat.linear x (Flat.transpose D (Pi.single i 1)) = D x i
  rw [swap]
  change Flat.linear (Flat.coords ((Flat.linear (Pi.single i 1)).comp D)) x = _
  rw [Flat.linear_coords, LinearMap.comp_apply]
  simp [Flat.eval_linear, Pi.single_apply]

/-- Transposition reverses the order of composition. -/
theorem transpose_comp (D : Word n →ₗ[ZMod 2] Word m) (E : Word a →ₗ[ZMod 2] Word n) :
    Flat.transpose (D.comp E) = (Flat.transpose E).comp (Flat.transpose D) := by
  apply LinearMap.ext
  intro w
  change Flat.coords ((Flat.linear w).comp (D.comp E)) =
    Flat.coords ((Flat.linear (Flat.coords ((Flat.linear w).comp D))).comp E)
  rw [Flat.linear_coords, LinearMap.comp_assoc]

/-- The projection reaches every value if its transpose has trivial kernel. -/
theorem comp_transpose_surjective (D : Word n →ₗ[ZMod 2] Word m)
    (A : Word n →ₗ[ZMod 2] Word a)
    (h : ∀ ξ : Word a, D (Flat.transpose A ξ) = 0 → ξ = 0) :
    Function.Surjective (A.comp (Flat.transpose D)) := by
  have hinj : Function.Injective (D.comp (Flat.transpose A)) := by
    intro ξ η e
    apply sub_eq_zero.mp
    apply h
    rw [map_sub, map_sub, sub_eq_zero]
    exact e
  simpa only [transpose_comp, transpose_transpose] using Flat.transpose_surjective hinj

end PolylogExtractors.Thick

end
