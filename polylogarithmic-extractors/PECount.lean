module

public import PEJointCellsTarget

public section
noncomputable section

/-! # Polynomial budgets under arithmetic and changes of input -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Bounded

theorem of_le (b : Bounded n g) (h : ∀ x, f x ≤ g x) : Bounded n f := by
  obtain ⟨c,hc⟩ := b
  exact ⟨c,fun x => (h x).trans (hc x)⟩

theorem const (a : ℕ) : Bounded n (fun _ => a) :=
  ⟨a,fun _ => le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) a)⟩

theorem self (n : X → ℕ) : Bounded n n := ⟨1, fun _ => by simp⟩

theorem add (a : Bounded n f) (b : Bounded n g) :
    Bounded n (fun x => f x + g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  refine ⟨max c d+1,fun x => ?_⟩
  let t := n x + 2
  calc
    _ ≤ t ^ max c d + t ^ max c d :=
      Nat.add_le_add ((hc x).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
        ((hd x).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    _ ≤ _ := by rw [← mul_two, pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

theorem mul (a : Bounded n f) (b : Bounded n g) :
    Bounded n (fun x => f x * g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨c+d,fun x => by rw [pow_add]; exact Nat.mul_le_mul (hc x) (hd x)⟩

theorem pow (a : Bounded n f) (d : ℕ) : Bounded n (fun x => f x ^ d) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨c*d,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (hc x) d⟩

theorem pull (a : Bounded n f) (π : Y → X) :
    Bounded (fun y => n (π y)) (fun y => f (π y)) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨c,fun y => hc (π y)⟩

theorem map (a : Bounded n f) (b : Bounded m (fun y => n (π y))) :
    Bounded m (fun y => f (π y)) := by
  obtain ⟨c,hc⟩ := a
  exact ((b.add (const 2)).pow c).of_le fun y => hc _

theorem fits (a : Bounded n f) : Fits n f := by
  obtain ⟨c,hc⟩ := a
  exact ⟨c, fun x => lt_of_le_of_lt (hc x) Nat.lt_two_pow_self⟩

end Bounded

namespace Fits

theorem of_le (b : Fits n g) (h : ∀ x, f x ≤ g x) : Fits n f := by
  obtain ⟨c,hc⟩ := b
  exact ⟨c,fun x => lt_of_le_of_lt (h x) (hc x)⟩

theorem of_lt {f : X → ℕ} (b : Bounded n g) (h : ∀ x, f x < 2^(g x)) : Fits n f := by
  obtain ⟨c,hc⟩ := b
  exact ⟨c, fun x => (h x).trans_le (Nat.pow_le_pow_right (by decide) (hc x))⟩

theorem map (a : Fits n f) (b : Bounded m (fun y => n (π y))) :
    Fits m (fun y => f (π y)) := by
  obtain ⟨c,hc⟩ := a
  exact of_lt ((b.add (.const 2)).pow c) fun _ => hc _

theorem mul (a : Fits n f) (b : Fits n g) : Fits n (fun x => f x * g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  let T := (Bounded.self n).add (.const 2)
  exact of_lt ((T.pow c).add (T.pow d)) fun x => by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hc x) (hd x)

theorem add (a : Fits n f) (b : Fits n g) : Fits n (fun x => f x + g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  let T := (Bounded.self n).add (.const 2)
  refine of_lt (((T.pow c).add (T.pow d)).add (.const 1)) fun x => ?_
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add ((hc x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    ((hd x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem shift (a : Bounded n f) : Fits n (fun x => 2^f x) :=
  of_lt (a.add (.const 1)) fun x => Nat.pow_lt_pow_right (by decide) (by omega)

end Fits

theorem Program.fits (h : Program n v r) : Fits n r := by
  induction h with
  | const a => exact (Bounded.const _).fits
  | load _ a _ => exact a
  | add _ _ a b => exact a.add b
  | sub _ _ a _ => exact a.of_le fun _ => Nat.sub_le _ _
  | mul _ _ a b => exact a.mul b
  | div _ _ a _ => exact a.of_le fun _ => Nat.div_le_self _ _
  | shift _ b _ => exact Fits.shift b
  | branch _ _ _ _ a b => exact (a.add b).of_le fun _ => by split <;> omega
  | loop _ _ _ _ space _ _ _ _ =>
    obtain ⟨c,h⟩ := space
    exact ⟨c,fun x => h x _ le_rfl⟩

end PolylogExtractors

end

/-! ## Reading programs in an extended register file -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Program

theorem agree (a : Program n v f) (e : ∀ x, f x = g x) : Program n v g :=
  (funext e : f = g) ▸ a

theorem chooseLE (a : Program n v f) (b : Program n v g)
    (c : Program n v h) (d : Program n v r) :
    Program n v (fun x => if f x ≤ g x then h x else r x) :=
  ((a.sub b).branch c d).agree fun x => by simp [Nat.sub_eq_zero_iff_le]

theorem chooseLT (a : Program n v f) (b : Program n v g)
    (c : Program n v h) (d : Program n v r) :
    Program n v (fun x => if f x < g x then h x else r x) :=
  (b.chooseLE a d c).agree fun x => by split <;> split <;> omega

theorem chooseEQ (a : Program n v f) (b : Program n v g)
    (c : Program n v h) (d : Program n v r) :
    Program n v (fun x => if f x = g x then h x else r x) :=
  (a.chooseLE b (b.chooseLE a c d) d).agree fun x => by split_ifs <;> omega

theorem mod (a : Program n v f) (b : Program n v g) :
    Program n v (fun x => f x % g x) :=
  (a.sub (b.mul (a.div b))).agree fun x => by
    have := Nat.div_add_mod (f x) (g x)
    omega

theorem power (a : Program n v f) (d : ℕ) : Program n v (fun x => f x ^ d) := by
  induction d with
  | zero => simpa using (const (n := n) (v := v) 1)
  | succ k ih => exact (ih.mul a).agree fun x => (pow_succ _ _).symm

theorem minVal (a : Program n v f) (b : Program n v g) :
    Program n v (fun x => min (f x) (g x)) :=
  (a.chooseLE b a b).agree fun _ => by split <;> omega

/-- The environment visible in a loop body. -/
abbrev localFile (v : X → ℕ → ℕ) (r : X → ℕ) (st : X → ℕ → ℕ) (z : Steps r) :=
  push z.2.val (push (st z.1 z.2.val) (v z.1))

/-- Maximum legal width along a loop, including the final value. -/
@[expose] def Space (n r : X → ℕ) (st : X → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ x j, j ≤ r x → st x j < 2^((n x + 2)^c)

theorem Space.map {st : X → ℕ → ℕ} (s : Space n r st)
    (b : Bounded m (fun y => n (π y))) :
    Space m (fun y => r (π y)) (fun y => st (π y)) := by
  obtain ⟨c,hc⟩ := s
  obtain ⟨d,hd⟩ := (b.add (.const 2)).pow c
  exact ⟨d,fun y j hj => (hc _ j hj).trans_le (Nat.pow_le_pow_right (by decide) (hd y))⟩

/-- Shift all indices from the insertion point onwards by the number of new registers. -/
private def skipBy (d a i : ℕ) := if i < d then i else i+a

private theorem slide (h : Program n v f) {Y : Type} {m : Y → ℕ}
    {w : Y → ℕ → ℕ} (π : Y → X) (d a : ℕ) (b : Bounded m (fun y => n (π y)))
    (e : ∀ y i, w y (skipBy d a i) = v (π y) i) :
    Program m w (fun y => f (π y)) := by
  induction h generalizing Y d with
  | const _ => exact .const _
  | @load A n v i _ width ih =>
    have p := ih π d b e
    have q : Program m w (fun y => skipBy d a (i (π y))) :=
      p.chooseLT (.const d) p (p.add (.const a))
    have h' := width.map b
    have eq : (fun y => w y (skipBy d a (i (π y)))) = (fun y => v (π y) (i (π y))) :=
      funext fun y => e _ _
    rw [← eq] at h' ⊢
    exact q.load h'
  | add _ _ ih ij => exact (ih π d b e).add (ij π d b e)
  | sub _ _ ih ij => exact (ih π d b e).sub (ij π d b e)
  | mul _ _ ih ij => exact (ih π d b e).mul (ij π d b e)
  | div _ _ ih ij => exact (ih π d b e).div (ij π d b e)
  | shift _ len ih => exact (ih π d b e).shift (len.map b)
  | branch _ _ _ ih ij ik => exact (ih π d b e).branch (ij π d b e) (ik π d b e)
  | @loop A n v r st _ time _ space _ ih ij ik =>
    refine loop (fun y => st (π y)) (ih π d b e) (time.map b) (ij π d b e)
      (Space.map space b) ?_
    refine ik (fun z : Steps (fun y => r (π y)) => ⟨π z.1,z.2⟩)
      (d+2) (b.pull Sigma.fst) ?_
    intro z i
    match i with
    | 0 => rfl
    | 1 => rfl
    | j+2 =>
      have q : skipBy (d+2) a (j+2) = skipBy d a j + 2 := by
        simp only [skipBy]
        split_ifs <;> omega
      rw [q]
      exact e _ _

/-- Reuse the whole computation inside a loop or under a reindexing. -/
theorem lift (h : Program n v f) (π : Y → X)
    (a : ℕ) (b : Bounded m (fun y => n (π y)))
    (e : ∀ y i, w y (i + a) = v (π y) i) :
    Program m w (fun y => f (π y)) :=
  slide h π 0 a b fun y i => by simpa [skipBy] using e y i

theorem up (h : Program n v f) (r : X → ℕ) (st : X → ℕ → ℕ) :
    Program (fun z : Steps r => n z.1) (localFile v r st) (fun z => f z.1) :=
  h.lift Sigma.fst 2 (.self _) fun _ _ => rfl

/-- File for a computation indexed by the iteration alone. -/
abbrev indexed (v : X → ℕ → ℕ) (r : X → ℕ) (z : Steps r) := push z.2.val (v z.1)

theorem ix (h : Program n v f) (r : X → ℕ) :
    Program (fun z : Steps r => n z.1) (indexed v r) (fun z => f z.1) :=
  h.lift Sigma.fst 1 (.self _) fun _ _ => rfl

theorem inLoop {a : Steps r → ℕ}
    (h : Program (fun z : Steps r => n z.1) (indexed v r) a)
    (s : X → ℕ → ℕ) :
    Program (fun z : Steps r => n z.1) (localFile v r s) a := by
  apply slide h id 1 1 (Bounded.self _)
  intro z i
  cases i with
  | zero => rfl
  | succ i =>
    have e : skipBy 1 1 (i+1) = i+2 := by simp [skipBy]
    rw [e]
    rfl

end Program

end PolylogExtractors

end

/-! ## Register bounds within a loop -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

namespace Program

variable {s : X → ℕ → ℕ}

theorem counter (b : Bounded n r) : Bounded (fun z : Steps r => n z.1)
    (fun z => z.2.val) := (b.pull Sigma.fst).of_le fun z => z.2.isLt.le

theorem Space.start (p : Space n r s) :
    Fits (fun z : Steps r => n z.1) (fun z => s z.1 z.2.val) := by
  obtain ⟨c,hc⟩ := p
  exact ⟨c, fun z => hc _ _ z.2.isLt.le⟩

end Program

end PolylogExtractors

end

/-! ## Small integer computations and polynomial counters -/

section

open Classical

namespace PolylogExtractors

variable {X Y Z : Type} {n f g h r : X → ℕ} {m : Y → ℕ}
  {v : X → ℕ → ℕ} {w : Y → ℕ → ℕ} {π : Y → X}

/-- A computable quantity bounded by a polynomial in the time scale. -/
structure Small (n : X → ℕ) (v : X → ℕ → ℕ) (f : X → ℕ) : Prop where
  /-- Register calculation. -/
  p : Program n v f
  /-- Bound on the value, not just its bit width. -/
  b : Bounded n f

namespace Small

theorem const (i : ℕ) : Small n v (fun _ => i) := ⟨.const _,.const _⟩

theorem agree (a : Small n v f) (e : ∀ x, f x = g x) : Small n v g :=
  (funext e : f = g) ▸ a

theorem add (a : Small n v f) (b : Small n v g) : Small n v (fun x => f x + g x) :=
  ⟨a.p.add b.p,a.b.add b.b⟩

theorem mul (a : Small n v f) (b : Small n v g) : Small n v (fun x => f x * g x) :=
  ⟨a.p.mul b.p,a.b.mul b.b⟩

theorem sub (a : Small n v f) (b : Small n v g) : Small n v (fun x => f x - g x) :=
  ⟨a.p.sub b.p,a.b.of_le fun _ => Nat.sub_le _ _⟩

theorem div (a : Small n v f) (b : Small n v g) : Small n v (fun x => f x / g x) :=
  ⟨a.p.div b.p,a.b.of_le fun _ => Nat.div_le_self _ _⟩

theorem mod (a : Small n v f) (b : Small n v g) : Small n v (fun x => f x % g x) :=
  ⟨a.p.mod b.p,a.b.of_le fun _ => Nat.mod_le _ _⟩

theorem power (a : Small n v f) (d : ℕ) : Small n v (fun x => f x ^ d) :=
  ⟨a.p.power d,a.b.pow d⟩

theorem minVal (a : Small n v f) (b : Small n v g) :
    Small n v (fun x => min (f x) (g x)) :=
  ⟨a.p.minVal b.p,a.b.of_le fun _ => min_le_left _ _⟩

theorem shift (a : Small n v f) : Program n v (fun x => 2 ^ f x) := a.p.shift a.b

theorem ix (a : Small n v f) (r : X → ℕ) :
    Small (fun z : Steps r => n z.1) (Program.indexed v r) (fun z => f z.1) :=
  ⟨a.p.ix _,a.b.pull Sigma.fst⟩

theorem up (a : Small n v f) (r : X → ℕ) (st : X → ℕ → ℕ) :
    Small (fun z : Steps r => n z.1) (Program.localFile v r st) (fun z => f z.1) :=
  ⟨a.p.up _ _,a.b.pull Sigma.fst⟩

theorem index (a : Small n v r) :
    Small (fun z : Steps r => n z.1) (Program.indexed v r) fun z => z.2.val :=
  ⟨.load (.const 0) (Program.counter a.b).fits,Program.counter a.b⟩

theorem step (a : Small n v r) (st : X → ℕ → ℕ) :
    Small (fun z : Steps r => n z.1) (Program.localFile v r st) fun z => z.2.val :=
  ⟨a.index.p.inLoop st,Program.counter a.b⟩

end Small

namespace Program

open Finset

theorem state {st : X → ℕ → ℕ} (s : Space n r st) :
    Program (fun z : Steps r => n z.1) (localFile v r st) fun z => st z.1 z.2.val :=
  .load (.const 1) s.start

theorem Space.width {st : X → ℕ → ℕ} (b : Bounded n g)
    (e : ∀ x j, j ≤ r x → st x j < 2 ^ g x) : Space n r st := by
  obtain ⟨c,hc⟩ := b
  exact ⟨c,fun x j hj => (e x j hj).trans_le (Nat.pow_le_pow_right (by decide) (hc _))⟩

theorem Space.bound {st : X → ℕ → ℕ} (b : Fits n g)
    (e : ∀ x j, j ≤ r x → st x j ≤ g x) : Space n r st := by
  obtain ⟨c,hc⟩ := b
  exact ⟨c,fun x j hj => lt_of_le_of_lt (e x j hj) (hc _)⟩

theorem Space.poly {st : X → ℕ → ℕ} (b : Bounded n g)
    (e : ∀ x j, j ≤ r x → st x j ≤ g x) : Space n r st :=
  bound b.fits e

theorem rangeSum (a : Small n v r) {q : X → ℕ → ℕ}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => q z.1 z.2.val) :
    Program n v (fun x => ∑ i ∈ range (r x), q x i) := by
  let st := fun x j => ∑ i ∈ range j, q x i
  have s : Space n r st := by
    obtain ⟨c,hc⟩ := p.fits
    have e := ((Bounded.self n).add (.const 2)).pow c
    refine Space.bound (a.b.fits.mul (Fits.shift e)) fun x j hj => ?_
    have t := sum_le_card_nsmul (range j) (q x) (2^((n x + 2)^c))
      fun i hi => (hc ⟨x,i,(mem_range.mp hi).trans_le hj⟩).le
    rw [card_range, smul_eq_mul] at t
    exact t.trans (Nat.mul_le_mul_right _ hj)
  refine loop st a.p a.b ?_ s ?_
  · exact (const 0).agree fun x => by simp [st]
  · exact ((state s).add (p.inLoop st)).agree fun z => (sum_range_succ _ _).symm

theorem finSum (a : Small n v r) {q : (x : X) → Fin (r x) → ℕ}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => q z.1 z.2) :
    Program n v (fun x => ∑ i, q x i) := by
  simp_rw [sum_fin_eq_sum_range]
  apply rangeSum a
  exact p.agree fun z => by rw [dite_eq_left z.2.isLt]

end Program

end PolylogExtractors

end
