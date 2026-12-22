module

public import PEJointCellsSumFresh

public section
noncomputable section

/-! # Transposition preserves the precision of every factor -/

section

open Classical
namespace PolylogExtractors

theorem LevelTest.flip {X Y : Type} [Finite X] [Finite Y] {F : X → Y → ℝ} {ρ z : ℕ}
    (h : LevelTest F ρ z) : LevelTest (fun y x => F x y) ρ z := by
  obtain ⟨s,Ω,I,p,M,hp,h1,hM,he⟩ := h
  exact ⟨fun y x => s x y,Ω,I,p,fun w => (M w).transpose,hp,h1,
    fun w => (Matrix.rank_transpose _).le.trans (hM w), fun y x => he x y⟩

theorem ProductTest.flip {X Y : Type} [Finite X] [Finite Y] {F : X → Y → ℝ} {ρ P T : ℕ}
    (hf : ProductTest F ρ P T) : ProductTest (fun y x => F x y) ρ P T := by
  obtain ⟨p,hp,g,hg,eq⟩ := hf
  refine ⟨p,hp,fun i y x => g i x y,?_,fun y x => eq x y⟩
  intro i
  obtain ⟨z,hz,hu,h⟩ := hg i
  exact ⟨z,hz,hu,h.flip⟩

end PolylogExtractors

end

/-! ## The same sum map under each disclosure at equal entropy -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.SumBox

private def swapInput {k l n : ℕ} (e : k = l) (Y : Word l ↪ Word n) : Word k ↪ Word n :=
  ⟨fun x => Y (e ▸ x), by subst l;exact Y.injective⟩

private theorem reversed {k l n u d : ℕ} (e : k = l)
    (X : Word k ↪ Word n) (Y : Word l ↪ Word n)
    (A : Word k → Word l → Word u) (F : Word n × Word n → Word d) :
    distance (fair k) (fair l) (fun _ _ => 1) (fun x y => (x,A x y))
      (fun x y => F (read .sum (X x) (Y y))) =
    distance (fair k) (fair l) (fun _ _ => 1) (fun x y => (y,A (e.symm ▸ y) (e ▸ x)))
      (fun x y => F (read .sum (swapInput e Y x) (swapInput e.symm X y))) := by
  subst l
  unfold distance
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [read,cond,add_comm (X x) (Y y),mul_comm (fair k x) (fair k y)]
  by_cases h : (x,A x y) = r <;> simp only [h,↓reduceIte]
  rfl

variable {p : CellCase} (q : SumBox p)

theorem one (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)
    (A : Obs p) (h : Observed A p.ρ) :
    Represents p .sum A
      (distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1) (fun x y => (p.tag .sum y,A x y))
        (fun x y => q.run (read .sum (X x) (Y y)))) := by
  have e := (q.ready X Y).represents q.pay.precision (q.sum_fresh X Y) h
  exact e

theorem works : Works p .sum q.run := by
  intro X Y A h
  refine ⟨q.one X Y A h,?_⟩
  intro _ e
  rw [reversed e X Y A q.run]
  exact q.one _ _ (reverse e A) (fun i => pull_level (h i).flip
    (fun x => e ▸ x) (fun y => e.symm ▸ y))

end PolylogExtractors.JointCells.SumBox

end

/-! ## Both output laws on the admitted domain -/

section

namespace PolylogExtractors.JointCells.Admit

theorem works {A : ℕ} {a : Kit A} {p : CellCase} (h : Admit a p) (m : Mode) :
    p.u+p.r ≤ p.small ∧ Works p m (h.output m) := by
  refine ⟨h.space.available,?_⟩
  cases m
  · exact h.pair.works
  exact h.sum.works

end PolylogExtractors.JointCells.Admit

end

/-! ## Computing the lengths from the seven numerical inputs -/

section

namespace PolylogExtractors.JointCells
open Layout

/-- Uniform computations and polynomial bounds for all seven numerical cell parameters. -/
structure File {X : Type} (N : X → ℕ) (v : X → ℕ → ℕ) (p : X → CellCase) : Prop where
  n : Small N v (fun x => (p x).n)
  x : Small N v (fun x => (p x).k₁)
  y : Small N v (fun x => (p x).k₂)
  u : Small N v (fun x => (p x).u)
  rho : Small N v (fun x => (p x).ρ)
  r : Small N v (fun x => (p x).r)
  H : Small N v (fun x => (p x).H)

variable {X : Type} {N₀ k l : X → ℕ} {v : X → ℕ → ℕ}
  {p : X → CellCase}

theorem ratio_program {V j : X → ℕ} (a : Small N₀ v V) (b : Small N₀ v j) :
    Small N₀ v (fun x => readRatio (V x) (j x)) := by
  have c := ((b.add a).sub (.const 1)).div a
  have e : Small N₀ v (fun x => max 1 ((j x+V x-1)/V x)) :=
    ((Small.const 1).add (c.sub (.const 1))).agree (fun x => by omega)
  exact (Small.const 1).add (e.clog (by decide : 1 < 2))

namespace File
variable (h : File N₀ v p)
include h

theorem quarter : Small N₀ v (fun x => (p x).small/4) :=
  (h.x.minVal h.y).div (.const _)

theorem prec : Small N₀ v (fun x => L (p x)) :=
  ((Small.const 128).mul h.H).mul ((h.n.scale.add h.u).add h.r)

theorem prob : Small N₀ v (fun x => V (p x)) := (Small.const 20).mul h.prec

theorem shortBits : Small N₀ v (fun x => early (p x)) := (Small.const _).mul h.prec

theorem extra : Small N₀ v (fun x => last (p x)) := Shear.width_small h.prec

theorem seedBits : Small N₀ v (fun x => d (p x)) := h.shortBits.add h.extra

theorem key (C : ℕ) : Small N₀ v (fun x => g (p x) C) :=
  ((Small.const C).mul h.prob).mul (ratio_program h.prob h.n)

theorem entropy (C : ℕ) (b : Small N₀ v k) : Small N₀ v (fun x => K (p x) C (k x)) :=
  (b.sub (h.key C)).sub ((Small.const 40).mul h.prec)

theorem mid (C : ℕ) (b : Small N₀ v k) : Small N₀ v (fun x => N (p x) C (k x)) :=
  (h.entropy C b).sub ((Small.const 8).mul h.prob)

theorem total : Small N₀ v (fun x => Layout.loss (p x)) := (h.seedBits.add h.u).add h.r

theorem fst : Small N₀ v (fun x => first (p x)) := h.total.div (.const 2)

theorem snd : Small N₀ v (fun x => second (p x)) := h.total.sub h.fst

theorem cut (C : ℕ) (b : Small N₀ v k) (t : Small N₀ v l) :
    Small N₀ v (fun x => tail (p x) C (k x) (l x)) :=
  (b.sub t).sub (h.key C)

end File
end PolylogExtractors.JointCells

end

/-! ## Running a program on a finite file of computed registers -/

section

namespace PolylogExtractors.Program

variable {X Y : Type} {n f : X → ℕ} {v : X → ℕ → ℕ} {m : Y → ℕ} {w : Y → ℕ → ℕ}

/-- An indexed read from d computed registers, extended with zeros. -/
theorem readComputed {u : X → ℕ → ℕ} (idx : Program n v f) (d : ℕ)
    (reg : ∀ j, Program n v (fun x => u x j)) (tail : ∀ x j, d ≤ j → u x j = 0) :
    Program n v (fun x => u x (f x)) := by
  have read (k : ℕ) : Program n v (fun x => if f x < k then u x (f x) else 0) := by
    induction k with
    | zero => simpa using (Program.const (n := n) (v := v) 0)
    | succ k ih =>
      refine (idx.chooseEQ (.const k) (reg k) ih).agree fun x => ?_
      by_cases h : f x = k
      · simp [h]
      · simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, h, or_false, ite_false]
  exact (read d).agree fun x => by
    split
    · rfl
    · exact (tail x _ (by omega)).symm

/-- Substitute computed inputs into an arbitrary program. The scale of
    the inner program may be polynomial in the outer scale. -/
theorem runComputed (p : Program n v f) (π : Y → X)
    (b : Bounded m (fun y => n (π y))) (d : ℕ)
    (reg : ∀ j, Program m w (fun y => v (π y) j))
    (tail : ∀ y j, d ≤ j → v (π y) j = 0) : Program m w (fun y => f (π y)) := by
  induction p generalizing Y d with
  | const _ => exact .const _
  | load _ _ ih => exact readComputed (ih π b d reg tail) d reg tail
  | add _ _ ih ij => exact (ih π b d reg tail).add (ij π b d reg tail)
  | sub _ _ ih ij => exact (ih π b d reg tail).sub (ij π b d reg tail)
  | mul _ _ ih ij => exact (ih π b d reg tail).mul (ij π b d reg tail)
  | div _ _ ih ij => exact (ih π b d reg tail).div (ij π b d reg tail)
  | shift _ len ih => exact (ih π b d reg tail).shift (len.map b)
  | branch _ _ _ ih ij ik =>
    exact (ih π b d reg tail).branch (ij π b d reg tail) (ik π b d reg tail)
  | @loop A n v r st _ time _ space _ ih ij ik =>
    have bound := time.map b
    have size := Space.map space b
    refine .loop (fun y => st (π y)) (ih π b d reg tail) bound (ij π b d reg tail) size ?_
    refine ik (fun z : Steps (fun y => r (π y)) => ⟨π z.1, z.2⟩)
      (b.pull Sigma.fst) (d+2) ?_ ?_
    · intro j
      match j with
      | 0 => exact .load (.const 0) (counter bound).fits
      | 1 => exact state size
      | j+2 => exact (reg j).up (fun y => r (π y)) (fun y => st (π y))
    · intro z j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
      exact tail z.1 i (by omega)

end PolylogExtractors.Program

end

/-! ## Supplying the computed registers to the long read and short seed -/

section

namespace PolylogExtractors.JointCells

variable {X : Type} {N g : X → ℕ} {F : X → ℕ → ℕ} {C A : ℕ}

namespace LongRead
variable (a : LongRead C) {i : X → LongRequest}

theorem size_small
    (hn : Small N F (fun x => (i x).val.n)) (hk : Small N F (fun x => (i x).val.k))
    (hu : Small N F (fun x => (i x).val.u)) :
    Small N F (fun x => a.size (i x)) := by
  have bound := ((Small.const C).mul hu).mul (ratio_program hu hk)
  refine ⟨a.bits.runComputed i hn.b 3 ?_ ?_, bound.b.of_le (fun x => a.bound (i x))⟩
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact hu.p
    | j+3 => exact .const 0
  intro x j hj
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

theorem call (hn : Small N F (fun x => (i x).val.n))
    (hk : Small N F (fun x => (i x).val.k)) (hu : Small N F (fun x => (i x).val.u))
    {z : (x : X) → Word (g x)} {u : (x : X) → Word (i x).val.n}
    (hz : Program N F (fun x => number (z x))) (hx : Program N F (fun x => number (u x))) :
    Program N F (fun x => number (a.padded (i x) (g x) (z x) (u x))) := by
  have ht := a.size_small (i := i) hn hk hu
  refine a.cost.runComputed (fun x => ⟨i x,window (a.size (i x)) 0 (z x),u x⟩) hn.b 5 ?_ ?_
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact hu.p
    | 3 => exact hz.extract ht (.const 0)
    | 4 => exact hx
    | j+5 => exact .const 0
  intro x j hj
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

end LongRead

theorem Kit.call (a : Kit A) (i : X → JointCases A a.J)
    (hn : Small N F (fun x => (i x).val.n)) (hk : Small N F (fun x => (i x).val.k))
    (ha : Small N F (fun x => (i x).val.a)) (hd : Small N F (fun x => (i x).val.d))
    (hR : Small N F (fun x => (i x).val.R)) (hρ : Small N F (fun x => (i x).val.ρ))
    {z : (x : X) → Word (i x).val.n} (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number (a.G (i x) (z x))) := by
  refine a.cost.runComputed (fun x => ⟨i x,z x⟩) hn.b 7 ?_ ?_
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact ha.p
    | 3 => exact hd.p
    | 4 => exact hR.p
    | 5 => exact hρ.p
    | 6 => exact hz
    | j+7 => exact .const 0
  intro x j hj
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

end PolylogExtractors.JointCells

end

/-! ## Invoking the first read in an arbitrary register environment -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Supply
variable (a : Supply) {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Request}

theorem size_small
    (hn : Small N F (fun x => (i x).val.1.n)) (hk : Small N F (fun x => (i x).val.1.k))
    (hu : Small N F (fun x => (i x).val.1.u)) (hm : Small N F (fun x => (i x).val.2)) :
    Small N F (fun x => a.size (i x)) := by
  refine ⟨a.bits.runComputed i hn.b 4 ?_ ?_, ((Small.const (2^150)).mul hu).b.of_le
    (fun x => a.bound (i x))⟩
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact hu.p
    | 3 => exact hm.p
    | j+4 => exact .const 0
  · intro x j hj
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

theorem call {d : X → ℕ}
    (hn : Small N F (fun x => (i x).val.1.n)) (hk : Small N F (fun x => (i x).val.1.k))
    (hu : Small N F (fun x => (i x).val.1.u)) (hm : Small N F (fun x => (i x).val.2))
    {z : (x : X) → Word (d x)} {u : (x : X) → Word (i x).val.1.n}
    (hz : Program N F (fun x => number (z x))) (hx : Program N F (fun x => number (u x))) :
    Program N F (fun x => number (a.padded (i x) (d x) (z x) (u x))) := by
  have ht := a.size_small (i := i) hn hk hu hm
  refine a.cost.runComputed (fun x => ⟨i x,window (a.size (i x)) 0 (z x),u x⟩) hn.b 6 ?_ ?_
  · intro j
    match j with
    | 0 => exact hn.p
    | 1 => exact hk.p
    | 2 => exact hu.p
    | 3 => exact hm.p
    | 4 => exact hz.extract ht (.const 0)
    | 5 => exact hx
    | j+6 => exact .const 0
  · intro x j hj
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

end Supply

end PolylogExtractors.Comparison

end

/-! ## Evaluation steps in a register file of polynomial size -/

section

namespace PolylogExtractors.JointCells.File
open Layout

variable {X : Type} {A : ℕ} {a : Kit A} {N₀ k l t : X → ℕ} {v : X → ℕ → ℕ}
  {p : X → CellCase} (h : File N₀ v p) (b : ∀ x, Admit a (p x))

include h

theorem seed (l : ∀ x, (p x).n ≤ t x) (r : ∀ x, t x ≤ (p x).n+(p x).n)
    (ht : Small N₀ v t) {z : (x : X) → Word (t x)}
    (hz : Program N₀ v (fun x => number (z x))) :
    Program N₀ v (fun x => number (a.G ((b x).seed (t x) (l x) (r x)) (z x))) :=
  a.call (fun x => (b x).seed (t x) (l x) (r x)) ht h.quarter
    (((Small.const 10).mul h.H).mul h.seedBits) h.seedBits h.H h.rho (z := z) hz

theorem label {z : (x : X) → Word (early (p x))} {w : (x : X) → Word (p x).n}
    (hz : Program N₀ v (fun x => number (z x))) (hw : Program N₀ v (fun x => number (w x))) :
    Program N₀ v (fun x => number ((b x).label (z x) (w x))) :=
  a.early.call (i := fun x => (b x).short) h.n h.quarter h.prob (h.key a.C)
    (z := z) (u := w) hz hw

theorem middle (hk : Small N₀ v k) (l : ∀ x, (p x).small ≤ k x) (y : ∀ x, k x ≤ (p x).n)
    {z : (x : X) → Word (g (p x) a.C)} {w : (x : X) → Word (p x).n}
    (hz : Program N₀ v (fun x => number (z x))) (hw : Program N₀ v (fun x => number (w x))) :
    Program N₀ v (fun x => number ((b x).middle (k x) (l x) (y x) (z x) (w x))) :=
  a.late.call (i := fun x => (b x).long (k x) (l x) (y x)) h.n (h.entropy a.C hk) h.prob
    (z := z) (u := w) hz hw

theorem readTail (hk : Small N₀ v k) (hl : Small N₀ v l)
    (x₁ : ∀ x, (p x).small ≤ k x) (x₂ : ∀ x, k x ≤ (p x).n)
    {τ : (x : X) → Word (last (p x))} {z : (x : X) → Word (g (p x) a.C)}
    {w : (x : X) → Word (p x).n}
    (ht : Program N₀ v (fun x => number (τ x))) (hz : Program N₀ v (fun x => number (z x)))
    (hw : Program N₀ v (fun x => number (w x))) :
    Program N₀ v (fun x => number ((b x).readTail (k x) (l x) (x₁ x) (x₂ x)
      (τ x) (z x) (w x))) :=
  Shear.program h.prec (h.mid a.C hk) (h.cut a.C hk hl)
    (τ := τ) (w := fun x => (b x).middle (k x) (x₁ x) (x₂ x) (z x) (w x))
    ht (h.middle b hk x₁ x₂ hz hw)

end PolylogExtractors.JointCells.File

end
