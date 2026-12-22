module

public import PEJointCellsAdmit
public import PELargest

public section
noncomputable section

/-! # Padded reads, cell fibers and normalization of trials -/

section

open Classical

namespace PolylogExtractors

namespace Grid

open Finset Ordered

variable {n m : ℕ}

theorem append_avg (f : Word (n+m) → ℝ) :
    (avg fun x => avg fun y => f (Fin.append x y)) = avg f := by
  have h := Avg.reindex (Fin.appendEquiv n m) f
  rw [Avg.product] at h
  exact h

end Grid

end PolylogExtractors

end

/-! ## Restrict a hash to a support and supply extra independent seed bits -/

section

open Classical

namespace PolylogExtractors

namespace Lengths

open Finset

variable {n k l m s a u v d W j : ℕ}

theorem forward {μ : Word k → ℝ} (h : Source μ l)
    {g : Word k → Word n} (v : Function.Injective g) :
    Source (marginalLaw μ g) l := by
  refine ⟨Net.marg_pos h.1 g,(Net.marg_sum μ g).trans h.2.1,?_⟩
  intro y
  by_cases h' : ∃ x, g x = y
  · obtain ⟨x,rfl⟩ := h'
    simp only [marginalLaw,v.eq_iff,sum_ite_eq',mem_univ,↓reduceIte]
    exact h.2.2 x
  push Not at h'
  simp [marginalLaw,h']

theorem hash_score {X : Type} [Fintype X] (p : X → ℝ)
    (E : Word s → X → Word m) (T : Word s → Word m → ℝ) :
    TV.score (fair s) p (fun _ _ => 1) (fun r _ => r) E T =
      avg fun r => ∑ x, p x * (T r (E r x) - avg (T r)) := by
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg]

theorem restrict (g : Word k → Word n) (i : Function.Injective g)
    {E : Word s → Word n → Word m} (h : uniformError E l a) :
    uniformError (fun r x => E r (g x)) l a := by
  intro μ b
  obtain ⟨T,t,e⟩ := TV.optimal (fair s) μ (fun _ _ => 1) (fun r _ => r)
    (fun r x => E r (g x))
  have q := TV.bounded (p := fair s) (q := marginalLaw μ g) (w := fun _ _ => 1)
    (keep := fun r _ => r) (out := E) t
  rw [← e,hash_score]
  rw [hash_score] at q
  apply le_trans _ (q.trans (h _ (forward b i)))
  apply le_of_eq
  exact congrArg avg (funext fun r => Compression.moved μ g
    (fun x => T r (E r x) - avg (T r)))

theorem appended (x : Word s) (y : Word d) : window s 0 (Fin.append x y) = x := by
  funext i
  rw [window,Nat.zero_add]
  exact (Window.get (Fin.append x y) (Fin.castAdd d i)).trans (Fin.append_left _ _ _)

theorem pad_aux {E : Word s → Word k → Word m} (h : uniformError E l a) (d : ℕ) :
    uniformError (fun r : Word (s+d) => E (window s 0 r)) l a := by
  intro μ b
  obtain ⟨T,t,e⟩ := TV.optimal (fair (s+d)) μ (fun _ _ => 1) (fun r _ => r)
    (fun r => E (window s 0 r))
  rw [← e,hash_score,← Grid.append_avg,Avg.interchange]
  simp only [appended]
  apply Avg.le
  intro y
  have q := TV.bounded (p := fair s) (q := μ) (w := fun _ _ => 1)
    (keep := fun r _ => r) (out := E) (T := fun r => T (Fin.append r y))
    (fun _ _ => t _ _)
  rw [hash_score] at q
  exact q.trans (h μ b)

theorem pad {E : Word s → Word k → Word m} (h : uniformError E l a) (q : s ≤ d) :
    uniformError (fun r : Word d => E (window s 0 r)) l a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
  exact pad_aux h d
end Lengths
end PolylogExtractors

end

/-! ## Supplying unused random bits to the second read -/

section

namespace PolylogExtractors.JointCells

namespace LongRead
variable {C : ℕ} (l : LongRead C)

/-- Apply the long extractor to the required seed prefix, padding missing bits with zeros. -/
@[expose] def padded (i : LongRequest) (d : ℕ) (s : Word d) :
    Word i.val.n → Word (i.val.k - 8*i.val.u) :=
  l.out i (window (l.size i) 0 s)

theorem padded_law {i : LongRequest} {d : ℕ} (h : C*i.val.u*readRatio i.val.u i.val.k ≤ d) :
    Strong (l.padded i d) i.val.k i.val.u :=
  ⟨fun _ => (l.law i).1 _, Lengths.pad (E := l.out i) (a := i.val.u) (l := i.val.k)
    (l.law i).2 ((l.bound i).trans h)⟩

end LongRead
end PolylogExtractors.JointCells

end

/-! ## Linear maps with a longer key supplied by the caller -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Supply
variable (a : Supply)

/-- Linear short read using the required seed prefix with zero padding. -/
@[expose] def padded (i : Request) (s : ℕ) (z : Word s) :
    Word i.val.1.n →ₗ[𝔽] Word i.val.2 where
  toFun := a.out i (window (a.size i) 0 z)
  map_add' := (a.law i).1 (window (a.size i) 0 z)
  map_smul' b x := by
    rcases (show ∀ y : 𝔽, y = 0 ∨ y = 1 by decide) b with rfl|rfl
    · rw [zero_smul,RingHom.id_apply,zero_smul]
      have e := (a.law i).1 (window (a.size i) 0 z) 0 0
      rw [zero_add] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    · simp

end Supply

end PolylogExtractors.Comparison

end

/-! ## Retaining all the bits of the supplied key -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Supply
variable (a : Supply)

theorem padded_law {i : Request} (hs : 2^150*i.val.1.u ≤ d) :
    Strong (fun z => a.padded i d z) i.val.1.k i.val.1.u :=
  ⟨fun z => map_add (a.padded i d z),Lengths.pad (E := a.out i)
    (a := i.val.1.u) (l := i.val.1.k) (a.law i).2 ((a.bound i).trans hs)⟩

end Supply

end PolylogExtractors.Comparison

end

/-! ## Parameter calls to the two staggered reads -/

section

namespace PolylogExtractors.JointCells.Admit
open Layout

variable {A : ℕ} {a : Kit A} {p : CellCase} (h : Admit a p)

theorem mono_ratio {V k n : ℕ} (e : k ≤ n) : readRatio V k ≤ readRatio V n := by
  unfold readRatio
  apply Nat.add_le_add_left
  apply Nat.clog_mono_right
  exact max_le_max le_rfl (Nat.div_le_div_right (by omega))

include h in
theorem vrange : 1 ≤ V p ∧ scale p.n ≤ V p := by
  have lo := lower p h.space.four
  have hi := scale_le p h.space.four
  unfold V
  omega

/-- Request a g-bit label at one quarter of the smaller entropy. -/
@[expose] def short : Comparison.Request :=
  ⟨(⟨p.n,p.small/4,V p,h.space.hn,(Nat.div_le_self _ _).trans
     ((min_le_left _ _).trans h.space.x),h.vrange.1⟩,
   g p a.C),h.vrange.2,h.space.early_key⟩

/-- Long read request at entropy `K` after reserving the label and precision margin. -/
@[expose] def long (k : ℕ) (x : p.small ≤ k) (y : k ≤ p.n) : LongRequest :=
  ⟨⟨p.n,K p a.C k,V p,h.space.hn,
     (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans y),h.vrange.1⟩,
    h.vrange.2,(h.space.read_room x).2.1⟩

/-- Use the early seed to generate the label selecting the long read. -/
@[expose] def label (σ : Word (early p)) (x : Word p.n) : Word (g p a.C) :=
  a.early.padded h.short (early p) σ x

/-- Label-seeded long answer of length `N` before the final shear. -/
@[expose] def middle (k : ℕ) (x : p.small ≤ k) (y : k ≤ p.n) :
    Word (g p a.C) → Word p.n → Word (N p a.C k) :=
  a.late.padded (h.long k x y) (g p a.C)

theorem short_ok : Strong h.label (p.small/4) (V p) := by
  apply a.early.padded_law (i := h.short)
  change 2^150*(20*L p) ≤ 2^160*L p
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem long_ok (k : ℕ) (x : p.small ≤ k) (y : k ≤ p.n) :
    Strong (h.middle k x y) (K p a.C k) (V p) := by
  apply a.late.padded_law (i := h.long k x y)
  exact Nat.mul_le_mul_left _ (mono_ratio ((h.long k x y).val.hk))

end PolylogExtractors.JointCells.Admit

end

/-! ## A numerical output and its two support fibers -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

namespace Frame
variable {p : CellCase} {m : Mode} (q : Frame p m)

/-- Keys indexing the frame's outputs and their support fibers. -/
abbrev Key := Word q.key.d

/-- Evaluate the frame output using the key derived from the point itself. -/
@[expose] def run (w : Point p) := q.out (q.β w) w
/-- Trial pairing the point's tag and prescribed observation with its output under key `s`. -/
@[expose] def owner (s : q.Key) (i : Word p.u) (w : Point p) : p.Trial m :=
  ((p.tag m w.2,i),q.out s w)

theorem mem_base (z : p.Trial m) (w : Point p) :
    w ∈ q.base z ↔ p.tag m w.2 = z.1.1 ∧ q.out (q.index z.2) w = z.2 := by
  simp [base]

theorem mem_deck (A : Obs p) (z : p.Trial m) (w : Point p) :
    w ∈ q.deck A z ↔ w ∈ q.base z ∧ A w.1 w.2 = z.1.2 := mem_filter

theorem base_owner (s : q.Key) (i : Word p.u) (w : Point p) :
    q.base (q.owner s i w) = q.fst s (q.right s w.2) w.1 ×ˢ q.snd s (q.left s w.1) w.2 := by
  ext w'
  simp only [mem_base,owner,index_out,mem_product]
  exact q.fibers s _ _ _ _

theorem present (s : q.Key) (i : Word p.u) (w : Point p) :
    w ∈ q.base (q.owner s i w) := by
  rw [mem_base]
  simp [owner,index_out]

theorem index_owner (s : q.Key) (i : Word p.u) (w : Point p) :
    q.index (q.owner s i w).2 = s := q.index_out s w

theorem owner_unique {z : p.Trial m} {w : Point p} (h : w ∈ q.base z) :
    q.owner (q.index z.2) z.1.2 w = z := by
  obtain ⟨a,b⟩ := (q.mem_base z w).mp h
  simp only [owner,a,b]

end Frame
end PolylogExtractors.JointCells

end

/-! ## Uniform support pairs and uniform trials differ by the prescribed load -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode}

theorem bits_eq (h : p.u+p.r ≤ p.small) (m : Mode) :
    p.disclosed m + p.u + p.length m p.r + p.r = p.k₁ + p.k₂ := by
  unfold Context.small at h
  cases m <;> simp only [CellCase.disclosed,Context.length,Context.available,cond] <;> omega

theorem card_point (p : CellCase) :
    (Fintype.card (Point p):ℝ) = 2^(p.k₁+p.k₂) := by
  simp only [Fintype.card_prod,Nat.cast_mul,TV.card_real,pow_add]

theorem card_ratio (h : p.u+p.r ≤ p.small) (m : Mode) :
    (Fintype.card (Point p):ℝ) = Fintype.card (p.Trial m) * load p := by
  rw [card_point,← bits_eq h m]
  simp only [Fintype.card_prod,Nat.cast_mul,TV.card_real,load,pow_add]

theorem scale_trials (h : p.u+p.r ≤ p.small)
    {F : p.Trial m → ℝ} {G : Point p → ℝ} (e : (∑ z, F z) = ∑ v, G v) :
    avg F = load p * avg G := by
  rw [avg,avg,e,card_ratio h m]
  have b : load p ≠ 0 := by unfold load; positivity
  field_simp

theorem sum_abs_const {X : Type} [Fintype X] {W : X → ℝ} {c : ℝ}
    (h : ∀ x, |W x| ≤ c) : |∑ x, W x| ≤ Fintype.card X * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

theorem scale_obs (h : p.u+p.r ≤ p.small) (m : Mode) :
    (2:ℝ)^p.available m = M p * 2^(p.length m p.r) := by
  rw [M,← pow_add]
  congr 1
  unfold Context.small at h
  cases m <;> simp only [Context.length,Context.available,cond] <;> omega

end PolylogExtractors.JointCells

end
