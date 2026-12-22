module

public import PEEndpoint

public section
noncomputable section

/-! # Binary word operations, product fibers and hash cell counts -/

section

open Classical

namespace PolylogExtractors

namespace Pivot

open Finset Tower

variable {m l k j d h e : ℕ}

theorem read_add (x y : Word m) (i : ℕ) : digit (x+y) i = digit x i + digit y i := by
  simp only [digit]
  split <;> simp

end Pivot
end PolylogExtractors

end

/-! ## Computing the label of a position -/

section

open Classical

namespace PolylogExtractors

open Tower

namespace Program

variable {X : Type} {n j i h l : X → ℕ} {v : X → ℕ → ℕ}

theorem oneHot (f : Small n v l) {a : (x : X) → Fin (l x)}
    (p : Small n v (fun x => (a x).val)) :
    Program n v (fun x => number (Pi.single (a x) (1:ZMod 2))) := by
  apply bits f
  apply (f.index.p.chooseEQ (p.p.ix _) (.const 1) (.const 0)).agree
  intro s
  simp only [Pi.single_apply,Fin.val_inj]
  split <;> rfl

theorem wordAt (f : Small n v l) (p : Program n v i) :
    Program n v (fun x => number (Place.word (l x) (i x))) :=
  (p.mod f.shift).agree fun _ => (Place.number_word _ _).symm

end Program
end PolylogExtractors

end

/-! ## Normalization of the uniform law -/

section

open Classical

namespace PolylogExtractors

namespace Net

open Finset

namespace Board

theorem fair_sum (m : ℕ) : ∑ x, fair m x = 1 := by
  rw [show fair m = (fun _ => 1/(2:ℝ)^m) from rfl,sum_const,card_univ,nsmul_eq_mul,
    TV.card_real]
  field_simp

end Board
end Net
end PolylogExtractors

end

/-! ## Word sums and tests in uniform programs -/

section

open Classical

namespace PolylogExtractors

namespace Program

open Finset

variable {X : Type} {n l m r f g : X → ℕ} {v : X → ℕ → ℕ}

theorem binarySum {a b : (x : X) → Word (l x)} (e : Small n v l)
    (p : Program n v (fun x => number (a x)))
    (q : Program n v (fun x => number (b x))) :
    Program n v (fun x => number (a x + b x)) := by
  apply bits e
  simp only [Pi.add_apply]
  exact bitPlus ((p.ix l).bit (i := fun z => z.2) e.index)
    ((q.ix l).bit (i := fun z => z.2) e.index)

theorem sumWords (t : Small n v l) (s : Small n v r)
    {u : (x : X) → Fin (r x) → Word (l x)}
    (p : Program (fun z : Steps r => n z.1) (indexed v r) fun z => number (u z.1 z.2)) :
    Program n v (fun x => number (∑ i, u x i)) := by
  let q := fun x i => if h : i < r x then u x ⟨i,h⟩ else 0
  let st := fun x k => number (∑ i ∈ range k, q x i)
  have hst : Space n r st := .width t.b fun _ _ _ => Place.number_bound _
  have zero : ∀ x, 0 = st x 0 := by
    intro x
    simp [st,number]
  have e : Program n v (fun x => st x (r x)) := by
    refine .loop st s.p s.b ((const 0).agree zero) hst ?_
    have e' := binarySum (a := fun z : Steps r => ∑ i ∈ range z.2.val, q z.1 i)
      (b := fun z => u z.1 z.2) (t.up r st) (state hst) (p.inLoop st)
    exact e'.agree fun z => by simp [st,sum_range_succ,q,z.2.isLt]
  exact e.agree fun x => by rw [sum_fin_eq_sum_range]

/-- Numerical indicator. -/
@[expose] def truth (p : Prop) : ℕ := if p then 1 else 0

theorem wordZero {a : (x : X) → Word (l x)} (p : Program n v (fun x => number (a x))) :
    Program n v (fun x => truth (a x = 0)) := by
  refine (p.chooseEQ (.const 0) (.const 1) (.const 0)).agree fun x => ?_
  have e : number (a x) = 0 ↔ a x = 0 :=
    ⟨fun h => Place.inj (h.trans (by simp [number])),fun h => by simp [h,number]⟩
  simp only [truth,e]
  split <;> simp_all only

theorem notTest {p : X → Prop} (a : Program n v (fun x => truth (p x))) :
    Program n v (fun x => truth (¬p x)) := by
  refine (a.chooseEQ (.const 0) (.const 1) (.const 0)).agree fun x => ?_
  by_cases h : p x <;> simp [truth,h]

theorem existsTest (s : Small n v r) {p : (x : X) → Fin (r x) → Prop}
    (a : Program (fun z : Steps r => n z.1) (indexed v r) (fun z => truth (p z.1 z.2))) :
    Program n v (fun x => truth (∃ i, p x i)) := by
  have u := finSum s (q := fun x i => truth (p x i)) a
  refine (u.chooseEQ (.const 0) (.const 0) (.const 1)).agree fun x => ?_
  by_cases h : ∃ i, p x i
  · obtain ⟨i,e⟩ := h
    have l : 0 < ∑ j, truth (p x j) :=
      (by simp [truth,e] : 0 < truth (p x i)).trans_le
        (single_le_sum (f := fun j => truth (p x j)) (fun _ _ => Nat.zero_le _) (mem_univ _))
    rw [ite_eq_right l.ne',truth,ite_eq_left (show ∃ i, p x i from ⟨i,e⟩)]
  have e (i) : ¬ p x i := fun c => h ⟨i,c⟩
  simp [truth,e]

theorem forallTest (s : Small n v r) {p : (x : X) → Fin (r x) → Prop}
    (a : Program (fun z : Steps r => n z.1) (indexed v r) (fun z => truth (p z.1 z.2))) :
    Program n v (fun x => truth (∀ i, p x i)) := by
  have u := notTest (existsTest s (p := fun x i => ¬p x i) (notTest a))
  simpa using u

end Program
end PolylogExtractors

end

/-! ## Embedding the two words in complementary blocks -/

section

open Classical

namespace PolylogExtractors

namespace Lengths

open Finset

variable {n k l m s a u v d W j : ℕ}

open Compression

/-- The left embedding uses the first block of coordinates. -/
@[expose] def west (x : Word n) : Word (n+n) := Fin.append x 0

/-- The right embedding uses the complementary block. -/
@[expose] def east (y : Word n) : Word (n+n) := Fin.append 0 y

theorem blocks (x y : Word n) : west x + east y = Fin.append x y := by
  funext i
  cases i using Fin.addCases <;>
    simp only [Pi.add_apply,west,east,Fin.append_left,Fin.append_right,Pi.zero_apply,
      add_zero,zero_add]

theorem west_inj : Function.Injective (west (n := n)) := by
  intro x y h
  exact congrArg Prod.fst ((Fin.appendEquiv n n).injective
    (a₁ := (x,0)) (a₂ := (y,0)) h)

theorem east_inj : Function.Injective (east (n := n)) := by
  intro x y h
  exact congrArg Prod.snd ((Fin.appendEquiv n n).injective
    (a₁ := (0,x)) (a₂ := (0,y)) h)

end Lengths
end PolylogExtractors

end

/-! ## Product fibers for the numerical pair with crossed keys -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.PairBox

open Lengths

variable {p : CellCase} (q : PairBox p)
  (X : Word p.k₁ ↪ Word p.n) (Y : Word p.k₂ ↪ Word p.n)

theorem same (z : Word (q.s+q.e)) (x y x' y' : Word p.n) :
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    q.atKey z x' y' = q.atKey z x y ↔
      (q.L σ x' = q.L σ x ∧ q.R τ (q.L σ y) x' = q.R τ (q.L σ y) x) ∧
      (q.L σ y' = q.L σ y ∧ q.S τ (q.L σ x) y' = q.S τ (q.L σ x) y) := by
  intro σ τ
  rw [atKey,atKey, (packPair q.len).injective.eq_iff]
  simp only [Prod.ext_iff,true_and]
  constructor
  · rintro ⟨a,b,c,d⟩
    rw [a] at d
    rw [b] at c
    exact ⟨⟨b,d⟩,a,c⟩
  rintro ⟨⟨b,d⟩,a,c⟩
  change q.L σ y' = q.L σ y ∧ q.L σ x' = q.L σ x ∧
    q.S τ (q.L σ x') y' = q.S τ (q.L σ x) y ∧ q.R τ (q.L σ y') x' = q.R τ (q.L σ y) x
  rw [a,b]
  exact ⟨rfl,rfl,c,d⟩

/-- Rectangular output fibers for the two supports embedded in disjoint coordinate blocks. -/
@[expose] def frame : Frame p .pair where
  key := request p (p.n+p.n) (q.s+q.e)
  X := X.trans ⟨west,west_inj⟩
  Y := Y.trans ⟨east,east_inj⟩
  G := q.G
  out z w := q.atKey z (X w.1) (Y w.2)
  index v := ((packPair q.len).symm v).1
  index_out z w := by simp only [atKey,Equiv.symm_apply_apply]
  g := q.g
  left z x := q.L (Stagger.pieces q.s q.e z).1 (X x)
  right z y := q.L (Stagger.pieces q.s q.e z).1 (Y y)
  fst z c x :=
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    univ.filter fun u => q.L σ (X u) = q.L σ (X x) ∧ q.R τ c (X u) = q.R τ c (X x)
  snd z c y :=
    let σ := (Stagger.pieces q.s q.e z).1
    let τ := (Stagger.pieces q.s q.e z).2
    univ.filter fun u => q.L σ (Y u) = q.L σ (Y y) ∧ q.S τ c (Y u) = q.S τ c (Y y)
  fibers := by
    intro s x y x' y'
    simp only [mem_filter,mem_univ,true_and,CellCase.tag]
    exact q.same _ _ _ _ _
  separate := by
    intro x y x' y' _ h
    change west (X x') + east (Y y') = west (X x) + east (Y y) at h
    rw [blocks,blocks] at h
    have e : (X x',Y y') = (X x,Y y) := (Fin.appendEquiv p.n p.n).injective h
    exact Prod.ext (X.injective (congrArg Prod.fst e)) (Y.injective (congrArg Prod.snd e))

theorem ready : (q.frame X Y).Ready :=
  ⟨q.pay.joint,q.pay.levels.trans (Nat.le_add_left _ _),rfl,le_rfl,q.pay.reserve,
    q.pay.cap,q.pay.four,(Nat.le_mul_of_pos_left _
      (by decide : 0 < 2)).trans q.pay.precision,le_rfl⟩

theorem output (x y) :
    (q.frame X Y).run (x,y) = q.run (read .pair (X x) (Y y)) := by
  change q.atKey (q.G (west (X x) + east (Y y))) (X x) (Y y) = _
  rw [blocks]
  rfl

end PolylogExtractors.JointCells.PairBox

end

/-! ## The exact uniform-trial law -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode} {X Y : Type} [Fintype X] [Fintype Y]

theorem count_test [DecidableEq Y] (f : X → Y) (T : Y → ℝ) :
    (∑ y, ((univ.filter fun x => f x = y).card:ℝ) * T y) = ∑ x, T (f x) := by
  rw [← sum_fiberwise univ f (fun x => T (f x))]
  refine sum_congr rfl fun y _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg T (mem_filter.mp hx).2.symm

/-- Row index formed from the disclosure tag and the observed value. -/
@[expose] def row (m : Mode) (A : Obs p) (w : Point p) : p.Row m :=
  (p.tag m w.2,A w.1 w.2)

theorem mass_card (A : Obs p) (r : p.Row m) :
    mass A r = ((univ.filter fun w => row m A w = r).card:ℝ) := by
  rw [mass,← sum_boole,Fintype.sum_prod_type]
  simp [row,Prod.ext_iff]

theorem target_test (h : p.u+p.r ≤ p.small) (A : Obs p)
    (T : p.Row m → Answer p m → ℝ) :
    avg (fun z : p.Trial m => CellTable.target p m A z * T z.1 z.2) =
      load p * avg (fun v => avg (T (row m A v))) := by
  apply scale_trials h
  rw [Fintype.sum_prod_type,← count_test (row m A) (fun r => avg (T r))]
  refine sum_congr rfl fun r _ => ?_
  simp only [target_eq,mean,← mass_card,← mul_sum,avg,TV.card_real,scale_obs h m]
  have hM : M p ≠ 0 := by unfold M; positivity
  field_simp

theorem positive_avg [Nonempty X] (f : X → ℝ) (h : avg f = 0) :
    avg (fun x => pos (f x)) = avg (fun x => |f x|) / 2 := by
  rw [avg,div_eq_zero_iff] at h
  have hz := h.resolve_right (by exact_mod_cast (Fintype.card_pos (α := X)).ne')
  rw [avg,TV.positive hz,avg,div_right_comm]

/-- Indicator of strictly positive discrepancy, used to isolate excess mass. -/
@[expose] def flag (a : ℝ) : ℝ := if 0 < a then 1 else 0

theorem flag_mem (a : ℝ) : 0 ≤ flag a ∧ flag a ≤ 1 := by
  rw [flag]
  split <;> simp

theorem mul_flag (a : ℝ) : a * flag a = pos a := by
  rw [flag,pos]
  split
  · next h => rw [mul_one,max_eq_left h.le]
  · next h => rw [mul_zero,max_eq_right (le_of_not_gt h)]

end PolylogExtractors.JointCells

end

/-! ## Counting with the numerical seed and with the computed seed -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} (q : Frame p m)

theorem actual (A : Obs p) (u : p.Trial m) :
    q.hits A u = (univ.filter (fun z => (row m A z,q.run z) = u)).card := by
  unfold hits
  congr 1
  ext z
  simp only [mem_filter,mem_deck,mem_base,mem_univ,true_and,row,run,Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    exact ⟨⟨a,c⟩,d.symm ▸ b⟩
  rintro ⟨⟨a,c⟩,b⟩
  have d := (q.index_out (q.β z) z).symm.trans (congrArg q.index b)
  exact ⟨⟨⟨a,d ▸ b⟩,c⟩,d⟩

theorem numerical (A : Obs p) (u : p.Trial m) :
    (q.deck A u).card =
      (univ.filter (fun z : q.Key × Point p => (row m A z.2,q.out z.1 z.2) = u)).card := by
  refine card_bij (fun z _ => (q.index u.2,z)) ?_ (fun _ _ _ _ h => congrArg Prod.snd h) ?_
  · intro z hz
    have ⟨a,b⟩ := (q.mem_deck _ _ _).mp hz
    have ⟨c,d⟩ := (q.mem_base _ _).mp a
    exact mem_filter.mpr ⟨mem_univ _,Prod.ext (Prod.ext c b) d⟩
  rintro ⟨s,z⟩ hz
  simp only [mem_filter,row,Prod.ext_iff,mem_univ,true_and] at hz
  obtain ⟨⟨a,c⟩,b⟩ := hz
  have d := (q.index_out s z).symm.trans (congrArg q.index b)
  exact ⟨z,(q.mem_deck _ _ _).mpr ⟨(q.mem_base _ _).mpr ⟨a,d ▸ b⟩,c⟩,Prod.ext d.symm rfl⟩

/-- Number of d-bit seed values, viewed as a real number. -/
abbrev D : ℝ := 2^q.key.d
/-- Expected hit count when deck points receive independent uniform seeds. -/
@[expose] def expected (A : Obs p) (z : p.Trial m) : ℝ := (q.deck A z).card / q.D

theorem hits_test (h : p.u+p.r ≤ p.small) (A : Obs p)
    (T : p.Row m → Answer p m → ℝ) :
    avg (fun z : p.Trial m => (q.hits A z:ℝ) * T z.1 z.2) =
      load p * avg (fun v => T (row m A v) (q.run v)) := by
  apply scale_trials h
  simp_rw [actual]
  exact count_test (fun z => (row m A z,q.run z)) (fun z => T z.1 z.2)

theorem expected_test (h : p.u+p.r ≤ p.small) (A : Obs p)
    (T : p.Row m → Answer p m → ℝ) :
    avg (fun z : p.Trial m => q.expected A z * T z.1 z.2) =
      load p * avg (fun v => avg fun s => T (row m A v) (q.out s v)) := by
  apply scale_trials h
  simp only [expected,numerical,div_mul_eq_mul_div,← sum_div]
  rw [count_test (fun z : q.Key × Point p => (row m A z.2,q.out z.1 z.2))
    (fun z => T z.1 z.2),Fintype.sum_prod_type,sum_comm,sum_div]
  simp only [avg,TV.card_real,D]

end PolylogExtractors.JointCells.Frame

end
