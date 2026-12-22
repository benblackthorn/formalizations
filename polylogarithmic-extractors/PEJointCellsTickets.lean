module

public import PEJointCellsCounts

public section
noncomputable section

/-! # Fresh-key accuracy implies the required count approximation -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

namespace Frame

variable {p : CellCase} {m : Mode} {q : Frame p m}

theorem Fresh.flat (f : q.Fresh) (h : p.u+p.r ≤ p.small) (A : Obs p) :
    avg (fun z => |q.expected A z - CellTable.target p m A z|) ≤ 40 * load p * δ p := by
  have e := q.expected_test h A (fun _ _ => (1:ℝ))
  simp only [mul_one,Avg.const] at e
  let W := fun z => q.expected A z - CellTable.target p m A z
  have zero : avg W = 0 := by unfold W; rw [Avg.sub,e,total_mean,sub_self]
  let T := fun r z => flag (W (r,z))
  have b : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1 := fun _ _ => flag_mem _
  have d := f A T b
  have c : avg (fun z => W z * T z.1 z.2) ≤ 20 * load p * δ p := by
    simp only [W,sub_mul,Avg.sub,q.expected_test h,target_test h]
    rw [Avg.interchange,Avg.product (fun v => avg (T (row m A v)))]
    simp only [Avg.product (X := Word p.k₁) (Y := Word p.k₂), row]
    linarith only [mul_le_mul_of_nonneg_left d (by unfold load; positivity : 0 ≤ load p)]
  change avg (fun z => |W z|) ≤ _
  simp only [T,mul_flag,positive_avg W zero] at c
  linarith only [c]

theorem dyadic (q : Frame p m) : (q.U : ℝ) = 2*q.D*M p := by
  simp only [U,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,D,M,pow_add,pow_one]
  ring

theorem density_cap (A : Obs p) {z : p.Trial m} (a : q.keep z) :
    q.expected A z ≤ 2*M p := by
  rw [expected,div_le_iff₀ (by unfold D; positivity)]
  have e : (q.deck A z).card ≤ q.U :=
    (card_le_card (filter_subset _ _)).trans a
  exact (Nat.cast_le (α := ℝ) |>.mpr e).trans_eq (by rw [dyadic]; ring)

end Frame
end PolylogExtractors.JointCells

end

/-! ## Fixed address sets for a product of arbitrary fibers -/

section

open Classical Finset
namespace PolylogExtractors.JointCells
open Ordered

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {U j : ℕ}

/-- Enumerate s in U slots, activating none if s exceeds capacity. -/
@[expose] def slots (U : ℕ) (s : Finset X) :
    Slots (Fin U) (fun x => x ∈ s ∧ s.card ≤ U) := Classical.choice (by
  apply Slots.exists_slots
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_fin]
  by_cases h : s.card ≤ U <;> simp [h])

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem safe (s : Finset X) (t : Finset Y) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s.card*t.card ≤ U) : s.card ≤ U ∧ t.card ≤ U := by
  exact ⟨(Nat.le_mul_of_pos_right _ (card_pos.mpr ht)).trans h,
    (Nat.le_mul_of_pos_left _ (card_pos.mpr hs)).trans h⟩

theorem live_member (s : Finset X) (i : Fin U) (h : (slots U s).live i) :
    (slots U s).read i ∈ s :=
  ((slots U s).covers _ |>.mpr ⟨i,h,rfl⟩).1

/-- Expose just the first size. The two remaining restrictions are separate. -/
theorem split_size (s t U : ℕ) (hs : 0 < s) (ht : 0 < t) (w : ℝ) :
    (if s*t ≤ U then w else 0) =
      ∑ b : Fin U, if s = b.val+1 ∧ (b.val+1)*t ≤ U then w else 0 := by
  by_cases h : s*t ≤ U
  · have hu := (Nat.le_mul_of_pos_right _ ht).trans h
    let i : Fin U := ⟨s-1, by omega⟩
    have e : s = i.val+1 := by simp [i, Nat.sub_add_cancel hs]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact (ite_eq_left h).trans (ite_eq_left (And.intro e (e ▸ h))).symm
    intro b _ hb
    exact ite_eq_right (fun a => hb (Fin.ext (by omega)))
  rw [ite_eq_right h]
  symm
  refine sum_eq_zero fun b _ => ite_eq_right ?_
  exact fun a => h (a.1.symm ▸ a.2)

end PolylogExtractors.JointCells

end

/-! ## Replacement of one seed equation with an observation test -/

section

open Classical

namespace PolylogExtractors

namespace Ordered

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {j n d t : ℕ}

open Compression

variable (p : Seed) {G : Word p.n → Word p.d} (s : Word p.d)
  (k : Fin (j+1)) {μ ν : Word p.n → ℝ}
  (f g : Changes p.n j) {L R : Word p.n → ℝ}

theorem joint_measured (h : p.joint G) (a : Source μ p.k) (b : Source ν p.k)
    (c : j ≤ p.R) (l : Weight L) (r : Weight R)
    {F : Word p.n → Word p.n → ℝ} (u : ProductTest F p.ρ (scale p.n + p.a + p.d) (p.R+1)) :
    |∑ x, ∑ y, μ x * ν y *
      (F x y * (if distinct f g x y then L x * R y *
        diff s k (other G f g x y) (G (x+y)) else 0))| ≤ 2 * (1/(2:ℝ)^p.a) := by
  let T := fun v : Word p.n × (Fin j → Word p.d) =>
    fun z => R v.1 * rest s k v.2 * ind (z = s)
  have t (v z) : |T v z| ≤ 1 := by
    have e := rest_bdd s k v.2
    have m := Compression.unit (z = s)
    rw [show T v z = _ from rfl,abs_mul,abs_mul,abs_of_nonneg e.1,abs_of_nonneg m.1]
    refine le_trans ?_ (show (1:ℝ)*1*1 ≤ 1 by norm_num)
    exact mul_le_mul (mul_le_mul (r _) e.2 e.1 zero_le_one) m.2 m.1 (by norm_num)
  apply le_trans _ ((mul_le_mul_of_nonneg_left (h μ ν a b j c f g F L u l).1
    (show (0:ℝ) ≤ 2 by norm_num)))
  apply le_trans _ (Replace.signed _ _ _ _ _ (T := T) t)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  dsimp only [T]
  rw [center]
  split <;> ring

end Ordered

namespace JointCells

open Finset

variable {X Y X' Y' : Type} {ρ P j z T : ℕ}

theorem pull_level [Finite Y] [Finite Y'] {F : X → Y → ℝ} (h : LevelTest F ρ z)
    (f : X' → X) (g : Y' → Y) :
    LevelTest (fun x y => F (f x) (g y)) ρ z := by
  obtain ⟨s,Ω,I,p,M,hp,h1,hM,he⟩ := h
  exact ⟨fun x y => s (f x) (g y),Ω,I,p,fun w => (M w).submatrix f g,hp,h1,
    fun w => ((M w).rank_submatrix_le f g).trans (hM w),fun x y => he (f x) (g y)⟩

theorem more {F : X → Y → ℝ} (h : ProductTest F ρ P T) :
    ProductTest F ρ P (T+1) := by
  obtain ⟨n,b,e⟩ := h
  exact ⟨n,b.trans (Nat.le_succ _),e⟩

theorem extra {F G : X → Y → ℝ} (h : ProductTest F ρ P T)
    (a : 4 ≤ z) (b : z ≤ P) (g : LevelTest G ρ z) :
    ProductTest (fun x y => G x y * F x y) ρ P (T+1) := by
  obtain ⟨n,hn,U,hU,e⟩ := h
  refine ⟨n+1,Nat.succ_le_succ hn,Fin.cons (α := fun _ => X → Y → ℝ) G U,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact ⟨z,a,b,g⟩
    · rename_i i
      simpa only [Fin.cons_succ] using hU i
  intro x y
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,e x y]

theorem conjunction [Fintype X] [Fintype Y] (B : Fin j → X → Y → Prop)
    (W : X → Y → ℝ) {ε : ℝ} (b : j ≤ T)
    (hb : ∀ i, ∃ z, 4 ≤ z ∧ z ≤ P ∧ LevelTest (fun x y => sign (B i x y)) ρ z)
    (hw : ∀ F, ProductTest F ρ P T → |∑ x, ∑ y, F x y * W x y| ≤ ε) :
    |∑ x, ∑ y, if ∀ i, B i x y then W x y else 0| ≤ ε := by
  induction j generalizing W T with
  | zero =>
    have h := hw (fun _ _ => 1) ⟨0,Nat.zero_le _,fun _ _ _ => 1,
      fun i => Fin.elim0 i, fun _ _ => by simp⟩
    simpa using h
  | succ j ih =>
    cases T with
    | zero => omega
    | succ T =>
      let B' := fun i : Fin j => B i.succ
      obtain ⟨z,a,c,g⟩ := hb 0
      have plain := ih B' W (Nat.le_of_succ_le_succ b) (fun i => hb i.succ)
        (fun F h => hw F (more h))
      have marked := ih B' (fun x y => sign (B 0 x y) * W x y)
        (Nat.le_of_succ_le_succ b) (fun i => hb i.succ) (fun F h => by
          simpa only [mul_left_comm, mul_assoc] using hw _ (extra h a c g))
      have q := Ordered.split_sign _ _ (B 0) _ (fun x y => by split <;> simp) marked plain
      refine le_trans (le_of_eq ?_) q
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : B 0 x y <;> simp [Fin.forall_fin_succ,h,B']

end JointCells
end PolylogExtractors

end

/-! ## Transfer to the two support index spaces -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

open Ordered Compression

variable {n m j u : ℕ}

theorem move_pair {ν : Word m → ℝ} {μ : Word n → ℝ} {r : ℕ}
    (X : Word n → Word r) (Y : Word m → Word r) (F : Word r → Word r → ℝ) :
    (∑ x, ∑ y, marginalLaw μ X x * marginalLaw ν Y y * F x y) =
      ∑ x, ∑ y, μ x * ν y * F (X x) (Y y) := by
  simp only [mul_assoc,← mul_sum]
  rw [← moved]
  simp only [← moved]

variable {p : Seed} {G : Word p.n → Word p.d}
  {μ : Word n → ℝ} {ν : Word m → ℝ}
  {X : Word n → Word p.n} {Y : Word m → Word p.n}

theorem measured_indices (h : p.joint G)
    (s : Word p.d) (k : Fin (j+1)) (a : Source μ p.k) (b : Source ν p.k)
    (c : j ≤ p.R) (iX : Function.Injective X) (iY : Function.Injective Y)
    (f : Changes n j) (g : Changes m j) {L : Word n → ℝ} {R : Word m → ℝ}
    (l : Weight L) (r : Weight R)
    {F : Word n → Word m → ℝ} (t : ProductTest F p.ρ (scale p.n+p.a+p.d) (p.R+1)) :
    |∑ x, ∑ y, F x y * (μ x * ν y *
      (if ∀ i, X (f i x) + Y (g i y) ≠ X x + Y y then L x * R y *
        diff s k (fun i => G (X (f i x) + Y (g i y))) (G (X x + Y y)) else 0))| ≤
      2 * (1/(2:ℝ)^p.a) := by
  let aX := Function.invFun X
  let aY := Function.invFun Y
  have ax (x) : aX (X x) = x := Function.leftInverse_invFun iX _
  have ay (y) : aY (Y y) = y := Function.leftInverse_invFun iY _
  have q : ProductTest (fun x y => F (aX x) (aY y)) p.ρ (scale p.n+p.a+p.d) (p.R+1) := by
    obtain ⟨d,hd,Z,hZ,e⟩ := t
    refine ⟨d,hd,fun i x y => Z i (aX x) (aY y),?_,fun x y => e _ _⟩
    intro i
    obtain ⟨z,hz,hp,ht⟩ := hZ i
    exact ⟨z,hz,hp,pull_level ht _ _⟩
  have e := Ordered.joint_measured p s k
    (fun i x => X (f i (aX x))) (fun i y => Y (g i (aY y))) h
    (Lengths.forward a iX) (Lengths.forward b iY) c
    (L := fun x => L (aX x)) (R := fun y => R (aY y))
    (fun x => l _) (fun y => r _) q
  rw [move_pair] at e
  refine le_trans (le_of_eq ?_) e
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold other
  simp only [distinct,changed,ax,ay]
  rw [mul_left_comm (F x y)]

end PolylogExtractors.JointCells

end

/-! ## A single ticket list at fixed local labels -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

open Ordered Compression

variable {n m j u : ℕ}

variable {p : Seed} {G : Word p.n → Word p.d}
  {μ : Word n → ℝ} {ν : Word m → ℝ}
  {X : Word n → Word p.n} {Y : Word m → Word p.n}

/-- Weighted seed discrepancy when observations equal o and changed sums avoid the original. -/
@[expose] def probe (G : Word p.n → Word p.d) (X : Word n → Word p.n)
    (Y : Word m → Word p.n) (s : Word p.d) (k : Fin (j+1)) (f : Changes n j)
    (g : Changes m j) (A : Word n → Word m → Word u) (o : Word u)
    (L : Word n → ℝ) (R : Word m → ℝ) (x : Word n) (y : Word m) : ℝ :=
  if A x y = o ∧ (∀ i, A (f i x) (g i y) = o) ∧
      ∀ i, X (f i x) + Y (g i y) ≠ X x + Y y then L x * R y *
        diff s k (fun i => G (X (f i x) + Y (g i y))) (G (X x+Y y)) else 0

theorem probe_le (h : p.joint G)
    (s : Word p.d) (k : Fin (j+1)) (a : Source μ p.k) (b : Source ν p.k)
    (c : j ≤ p.R) (iX : Function.Injective X) (iY : Function.Injective Y)
    (f : Changes n j) (g : Changes m j) {L : Word n → ℝ} {R : Word m → ℝ}
    (l : Weight L) (r : Weight R) {A : Word n → Word m → Word u} (o : Word u)
    (obs : Observed A p.ρ) (prec : u+4 ≤ scale p.n + p.a + p.d) :
    |∑ x, ∑ y, μ x * ν y * probe (p := p) G X Y s k f g A o L R x y| ≤
      2 * (1/(2:ℝ)^p.a) := by
  let B := fun (i : Fin (j+1)) x y => A
    (Fin.cons (α := fun _ => Word n → Word n) id f i x) (Fin.cons
      (α := fun _ => Word m → Word m) id g i y) = o
  have hb (i) : ∃ z, 4 ≤ z ∧ z ≤ scale p.n + p.a + p.d ∧
      LevelTest (fun x y => sign (B i x y)) p.ρ z :=
    ⟨u+4,by omega,prec,pull_level (obs o) (Fin.cons
      (α := fun _ => Word n → Word n) id f i) (Fin.cons (α := fun _ => Word m → Word m) id g i)⟩
  have e := conjunction B _ (Nat.succ_le_succ c) hb
    (fun _ t => measured_indices h s k a b c iX iY f g l r t)
  refine le_trans (le_of_eq ?_) e
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [probe,Fin.forall_fin_succ,B,Fin.cons_zero,Fin.cons_succ,id_eq]
  split_ifs <;> first | rfl | tauto | simp only [mul_zero]

end PolylogExtractors.JointCells

end

/-! ## Separate changes for competing pairs at fixed local labels -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

open Ordered

variable {p : CellCase} {m : Mode} (q : Frame p m) {j : ℕ}

/-- One slot address in each factor of a rectangular fiber. -/
abbrev Ticket := Fin q.U × Fin q.U
/-- Ordered list of j slot pairs for selecting competing points. -/
abbrev ListAt (j : ℕ) := Fin j → q.Ticket

/-- First-coordinate changes read from ticket addresses at a fixed right label. -/
@[expose] def getX (s : q.Key) (t : q.ListAt j) (b : Word q.g) : Changes p.k₁ j :=
  fun i x => (slots q.U (q.fst s b x)).read (t i).1

/-- Second-coordinate changes read from ticket addresses at a fixed left label. -/
@[expose] def getY (s : q.Key) (t : q.ListAt j) (a : Word q.g) : Changes p.k₂ j :=
  fun i y => (slots q.U (q.snd s a y)).read (t i).2

/-- Check first fiber size v+1, distinct ticket pairs and active first slots. -/
@[expose] def loadX (s : q.Key) (t : q.ListAt j) (v : Fin q.U)
    (b : Word q.g) (x : Word p.k₁) : ℝ :=
  if (q.fst s b x).card = v.val+1 ∧ Function.Injective t ∧
      ∀ i, (slots q.U (q.fst s b x)).live (t i).1 then 1 else 0

/-- Retain the row weight when second slots are active and the rectangle fits. -/
@[expose] def loadY (s : q.Key) (t : q.ListAt j) (v : Fin q.U) (w : p.Row m → ℝ)
    (o : Word p.u) (a : Word q.g) (y : Word p.k₂) : ℝ :=
  if (v.val+1)*(q.snd s a y).card ≤ q.U ∧
      ∀ i, (slots q.U (q.snd s a y)).live (t i).2 then w (p.tag m y,o) else 0

/-- Weighted seed comparison for prescribed tickets and a proposed first fiber size. -/
@[expose] def ticket (A : Obs p) (w : p.Row m → ℝ)
    (s : q.Key) (o : Word p.u) (k : Fin (j+1)) (t : q.ListAt j)
    (v : Fin q.U) (z : Point p) : ℝ :=
  probe (p := q.key) q.G q.X q.Y s k (q.getX s t (q.right s z.2))
    (q.getY s t (q.left s z.1)) A o (q.loadX s t v (q.right s z.2))
    (q.loadY s t v w o (q.left s z.1)) z.1 z.2

theorem loadX_ok (s : q.Key) (t : q.ListAt j) (v : Fin q.U)
    (b : Word q.g) : Weight (q.loadX s t v b) := by
  intro x
  rw [loadX]
  split <;> simp

theorem loadY_ok (s : q.Key) (t : q.ListAt j) (v : Fin q.U)
    {w : p.Row m → ℝ} (h : Weight w) (o : Word p.u) (a : Word q.g) :
    Weight (q.loadY s t v w o a) := by
  intro y
  rw [loadY]
  split
  · exact h _
  simp

/-- Competing pairs obtained by reading the two slot addresses of each ticket. -/
@[expose] def entry (s : q.Key) (z : Point p) (t : q.ListAt j) : Fin j → Point p :=
  fun i => (q.getX s t (q.right s z.2) i z.1,q.getY s t (q.left s z.1) i z.2)

theorem tickets_different (s : q.Key) (z : Point p) (t : q.ListAt j)
    (l : ∀ i, (slots q.U (q.fst s (q.right s z.2) z.1)).live (t i).1)
    (r : ∀ i, (slots q.U (q.snd s (q.left s z.1) z.2)).live (t i).2) :
    (∀ i, q.X (q.getX s t (q.right s z.2) i z.1) +
      q.Y (q.getY s t (q.left s z.1) i z.2) ≠ q.X z.1 + q.Y z.2) ↔
      ∀ i, q.entry s z t i ≠ z := by
  apply forall_congr'
  intro i
  have e := (q.fibers s z.1 z.2 _ _).mpr
    ⟨live_member _ _ (l i), live_member _ _ (r i)⟩
  apply not_congr
  constructor
  · exact q.separate _ _ _ _ e.1
  exact fun h => congrArg (fun u : Point p => q.X u.1 + q.Y u.2) h

end PolylogExtractors.JointCells.Frame

end
