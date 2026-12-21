module

public import PEAvoidGood
public import PEFixHistoryBias

public section
noncomputable section

/-! # Turning a centered test into a failure probability -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}
variable {ι : Type} [Fintype ι]
theorem hit_bound {p ε : ℝ} (hμ : ∀ x y, 0 ≤ μ x y)
    (z : X → Y → Word d) (D : X → Y → Finset (Word d))
    (hp : ∀ x y, μ x y ≠ 0 → density (D x y) ≤ p)
    (he : |∑ x, ∑ y, μ x y * bias (D x y) (z x y)| ≤ ε) :
    mass μ (fun x y => z x y ∈ D x y) ≤ total μ * p + ε := by
  refine le_trans ?_ (add_le_add le_rfl ((le_abs_self _).trans he))
  simp only [mass,total,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hm : μ x y = 0
  · simp [hm]
  have h := mul_le_mul_of_nonneg_left (hp x y hm) (hμ x y)
  rw [bias,mul_sub]
  split <;> linarith

theorem Log.hit {p : ℝ} (L : Log U ι m) (e : Excludes S h μ U)
    (hμ : ∀ x y, 0 ≤ μ x y)
    (Z : ι → Word n →ₗ[𝔽] Word d) (D : ι → X → Finset (Word d))
    (hp : ∀ i x y, μ x y ≠ 0 → density (D i x) ≤ p)
    (hs : ∀ i x y, μ x y ≠ 0 → (D i x).Nonempty →
       ClearAt (Z i) (rows (L.map i)) (S x)) :
    mass μ (fun x y => Z (L.atPair x y) (U x y) ∈ D (L.atPair x y) x) ≤
       total μ * p + Fintype.card ι * ((2:ℝ)^d * (1/2^h)) := by
  refine hit_bound hμ (fun x y => Z (L.atPair x y) (U x y))
    (fun x y => D (L.atPair x y) x) (fun x y => hp _ x y) ?_
  refine L.transfer e Z (fun i x _ => bias (D i x)) ?_ (fun i x _ => bias_sum _) ?_
  · intro i a
    exact ⟨fun x => hat (bias (D i x)) a, fun _ => 1, fun x => hat_abs (bias_le _) a,
      fun _ => by simp, fun _ _ => (mul_one _).symm⟩
  · rintro i x y hm ⟨z,hz⟩
    apply hs i x y hm
    by_contra! ht
    exact hz (by rw [ht,bias_empty])

end PolylogExtractors.Comparison

end

/-! ## Conditions on a fixed record -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

theorem ClearAt.mono {Z : Word n →ₗ[𝔽] Word d} {s : Finset (Word n)}
    {B D : Submodule 𝔽 (Word n)} (e : ClearAt Z B s) (h : D ≤ B) :
    ClearAt Z D s :=
  fun a b hb => e a b (h hb)

theorem ClearAt.after {Z : Word n →ₗ[𝔽] Word w} {s : Finset (Word n)}
    {B : Submodule 𝔽 (Word n)} (e : ClearAt Z B s) {R : Word w →ₗ[𝔽] Word d}
    (hi : Function.Injective (Flat.transpose R)) : ClearAt (R.comp Z) B s := by
  intro a b hb h
  rw [transpose_comp, LinearMap.comp_apply] at h
  exact hi ((e _ b hb h).trans (map_zero _).symm)

theorem clear_of_read {Z : Word n →ₗ[𝔽] Word w} {s : Finset (Word n)}
    {B : Submodule 𝔽 (Word n)} {F : Word w →ₗ[𝔽] Word d}
    (h : Avoid.clear (Flat.transpose Z) B (cost J s) F) :
    ClearAt (F.comp Z) B s := by
  intro a b hb he
  rw [transpose_comp, LinearMap.comp_apply] at he
  exact h a (Avoid.mem.mpr ⟨b,hb,unit he⟩)

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

/-- Query space of the transcript and the named rivals. -/
@[expose] def span (i : A.Index) (I : Finset (Fin r)) :=
  rows (A.log.map i) ⊔ hull (A.words R O i) I

@[expose] def safe (s : Finset (Word n)) (J q : ℕ) (i : A.Index) (I : Finset (Fin r)) :=
  Avoid.good (Flat.transpose (O none)) (A.span R O i I) (cost J s) q
    (R.draw (A.keys i none))

theorem restrict {s : Finset (Word n)} {i : A.Index} {I K : Finset (Fin r)}
    (e : A.safe R O s J q i K) (sub : I ⊆ K) : A.safe R O s J q i I :=
  Avoid.mono (sup_le_sup le_rfl (hull_mono (A.words R O i) sub)) e

theorem safe_head {s : Finset (Word n)} {i : A.Index} {I : Finset (Fin r)}
    (e : A.safe R O s J q i I) :
    ClearAt (A.heads R O i none) (A.span R O i I) s :=
  (clear_of_read e.1).after R.onto

end Stage

end PolylogExtractors.Comparison

end

/-! ## The two probability bounds used in each round -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

/-- On a fixed record, the first read depends only on the query and
the two spaces of rows, not on the law generating the record. -/
@[expose] def Reads.shortLaw (R : Reads l w d) (q H : ℕ) :=
  ∀ {n : ℕ} (Z : Word n →ₗ[𝔽] Word w)
    (B C : Submodule 𝔽 (Word n)) (g : Word n → ℕ),
    Triangle g → Module.finrank 𝔽 C ≤ w/4 →
    (Avoid.tube (Flat.transpose Z) B g (2*q)).card < 2^(w/4) →
    density (univ.filter fun z => ¬ Avoid.clear (Flat.transpose Z) (B ⊔ C) g (R.short z))
      ≤ 1/(2:ℝ)^H

/-- For the long read only the row of the distinguished word matters. -/
@[expose] def Reads.longLaw (R : Reads l w d) (Z : Word n →ₗ[𝔽] Word l)
    (s : Finset (Word n)) (J q H : ℕ) :=
  ∀ B : Submodule 𝔽 (Word n), Module.finrank 𝔽 B ≤ l/16 →
    density (univ.filter fun z =>
      ¬ Avoid.good (Flat.transpose Z) B (cost J s) q (R.draw z)) ≤ 2/(2:ℝ)^H

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

@[expose] def accepted (s : Finset (Word n)) (J q : ℕ)
    (I K : Finset (Fin r)) (i : A.Index) :=
  A.safe R O s J q i I ∧ A.safe R O s J q i K

end Stage

end PolylogExtractors.Comparison

end

/-! ## The two reads on a common key length -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance

@[expose] def request (N u j : ℕ)
    (hs : scale N ≤ u) (hu : 1 ≤ u) (hj : 4*u ≤ j) (hn : 80*j ≤ N) : Request :=
  ⟨(⟨N,10*j,u,by omega,by omega,hu⟩,j),hs, by change max (10*j) (j+4*u) ≤ 10*j; omega⟩

variable (i : Cases)

@[expose] def drawCall :=
  request (len i.val) (8*H i.val) (w i.val)
    (levels i.val i.property le_rfl)
    (Nat.mul_pos (by decide) (large _)) ((enough_error _).trans (middle _)) (fits _)

@[expose] def shortCall :=
  request (w i.val) (8*H i.val) (D i.val)
    (levels i.val i.property (wide _))
    (Nat.mul_pos (by decide) (large _)) (enough_error _) (read_width _).1

@[expose] def reader (s : Supply) : Reads (len i.val) (w i.val) (D i.val) where
  draw := s.padded (drawCall i) (D i.val)
  head := Six.cut (w i.val) (D i.val) 0
  short := s.padded (shortCall i) (D i.val)
  onto := cut_onto (middle _)

theorem long_strong (s : Supply) :
    Strong (fun z => (reader i s).draw z) (10*w i.val) (8*H i.val) :=
  s.padded_law (i := drawCall i) (enough_bits i.val)

theorem short_strong (s : Supply) :
    Strong (fun z => (reader i s).short z) (10*D i.val) (8*H i.val) :=
  s.padded_law (i := shortCall i) (enough_bits i.val)

end Balance

end PolylogExtractors.Comparison

end

/-! ## Computing the stopping round without the data -/

section

namespace PolylogExtractors.Comparison
open Finset
variable {X : Type} {N b j : X → ℕ} {F : X → ℕ → ℕ}

theorem capacity_small (hb : Small N F b) (hj : Small N F j) :
    Small N F (fun x => capacity (b x) (j x)) := by
  let st := fun x i => capacity (b x) i
  have h (x) (i) (hi : i ≤ j x) : st x i ≤ 1+j x*b x :=
    (ceiling _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have bd := (Bounded.const (n := N) 1).add (hj.b.mul hb.b)
  have hs : Program.Space N j st := Program.Space.poly bd h
  refine ⟨Program.loop st hj.p hj.b (.const 1) hs ?_,bd.of_le (fun x => h x _ le_rfl)⟩
  have he := Program.state (v := F) hs
  exact (he.add (he.minVal (hb.up j st).p)).agree fun _ => rfl

theorem rounds_small {f : X → ℕ} (h : Small N F f) (ht : ∀ x, 1 ≤ f x) :
    Small N F (fun x => rounds (f x)) := by
  have hb := root_small h ht
  let r := fun x => 2*blockSize (f x)
  have hr : Small N F r := (Small.const 2).mul hb
  have hc := capacity_small (hb.ix r) hr.index
  have hq := (Small.const 1).minVal ((h.ix r).sub hc)
  refine ⟨?_,hr.b.of_le fun x => rounds_bound _⟩
  refine (Program.rangeSum (q := fun x i =>
    min 1 (f x-capacity (blockSize (f x)) i)) hr hq.p).agree ?_
  intro x
  have hc' (i) : min 1 (f x-capacity (blockSize (f x)) i) =
      if capacity (blockSize (f x)) i < f x then 1 else 0 := by split <;> omega
  simp_rw [hc']
  rw [← sum_filter]
  simp [rounds,r]

end PolylogExtractors.Comparison

end

/-! ## The loop parameters as computed integers -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
variable {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Cases}

structure Input (N : X → ℕ) (F : X → ℕ → ℕ) (i : X → Cases) : Prop where
  count : Small N F (fun x => (i x).val.T)
  half : Small N F (fun x => (i x).val.p)
  out : Small N F (fun x => (i x).val.d)

namespace Input

theorem load (i : X → Cases) (F : X → ℕ → ℕ)
    (ht : ∀ x, F x 1 = (i x).val.T) (hp : ∀ x, F x 2 = (i x).val.p)
    (hd : ∀ x, F x 3 = (i x).val.d) :
    Input (fun x => (i x).val.T+(i x).val.p) F i := by
  have b₀ := Bounded.self (fun x => (i x).val.T+(i x).val.p)
  exact ⟨Small.reg 1 ht (b₀.of_le fun _ => Nat.le_add_right _ _),
    Small.reg 2 hp (b₀.of_le fun _ => Nat.le_add_left _ _),
    Small.reg 3 hd (b₀.of_le fun x => (i x).val.hdp.trans (Nat.le_add_left _ _))⟩

variable (u : Input N F i)
include u

theorem steps : Small N F (fun x => rounds (i x).val.T) :=
  rounds_small u.count (fun x => (i x).val.hT)
theorem block : Small N F (fun x => b (i x).val) :=
  root_small u.count (fun x => (i x).val.hT)
theorem error : Small N F (fun x => H (i x).val) := (Small.const 2000).mul u.half
theorem size : Small N F (fun x => D (i x).val) := (Small.const (2^160)).mul u.error
theorem wide : Small N F (fun x => w (i x).val) :=
  ((Small.const 128).add ((Small.const 16).mul u.block)).mul u.size
theorem prefixSize : Small N F (fun x => v (i x).val) :=
  (Small.const (2^24)).mul u.size
theorem length : Small N F (fun x => len (i x).val) :=
  (((Small.const (2^32)).mul u.count).mul u.block).mul u.size

theorem up (t : X → ℕ) (st : X → ℕ → ℕ) :
    Input (fun x : Steps t => N x.1) (Program.localFile F t st) (fun x => i x.1) :=
  ⟨u.count.up t st,u.half.up t st,u.out.up t st⟩

end Input

theorem build_len : Program (fun i : Cases => i.val.T+i.val.p)
    (fun i => registers i.val.args) (fun i => len i.val) :=
  (Input.load (fun x : Cases => x) (fun i => registers i.val.args)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).length.p

end Balance

end PolylogExtractors.Comparison

end

/-! ## Computing both projected reads on the current state -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick
local notation "𝔽" => ZMod 2
variable {n m d h r l p J q : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Balance
variable {N : X → ℕ} {F : X → ℕ → ℕ} {i : X → Cases}

namespace Input

variable (u : Input N F i) (s : Supply)
variable {z : (x : X) → Word (len (i x).val)} {a : (x : X) → Word (D (i x).val)}
include u

theorem draw (ha : Program N F (fun x => number (a x))) (hz : Program N F (fun x => number (z x))) :
    Program N F (fun x => number ((reader (i x) s).draw (a x) (z x))) :=
  s.call (i := fun x => drawCall (i x)) (d := fun x => D (i x).val)
    (z := a) (u := z) u.length ((Small.const 10).mul u.wide)
    ((Small.const 8).mul u.error) u.wide ha hz

theorem short {y : (x : X) → Word (w (i x).val)}
    (hy : Program N F (fun x => number (y x))) :
    Program N F (fun x => number ((reader (i x) s).short ((reader (i x) s).head (y x)) (y x))) :=
  s.call (i := fun x => shortCall (i x)) (d := fun x => D (i x).val)
    (z := fun x => window (D (i x).val) 0 (y x)) (u := y) u.wide
    ((Small.const 10).mul u.size) ((Small.const 8).mul u.error) u.size
    (hy.extract u.size (.const 0)) hy

end Input

end Balance

end PolylogExtractors.Comparison

end

/-! ## Iterating the same two reads -/

section

open Classical Finset

namespace PolylogExtractors.Comparison
open Thick Compression
local notation "𝔽" => ZMod 2
variable {n m d h r l w J q H : ℕ} {X Y : Type}
variable {μ : X → Y → ℝ} {U : X → Y → Word n} {S : X → Finset (Word n)}

namespace Stage
variable (A : Stage U r d) (R : Reads l w d) (O : Marks r → Word n →ₗ[𝔽] Word l)

@[expose] def iter : ℕ → Stage U r d
  | 0 => A
  | t+1 => (iter t).advance R O

theorem iter_len (t : ℕ) :
    (A.iter R O t).len = A.len + t * (2*(r+1)*d) := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    simp only [iter,advance,Compression.count, ih,Nat.succ_mul t]
    rw [mul_assoc 2,two_mul]
    omega

/-- Membership in an initial event is known from every later history. -/
theorem remembered (P : A.Index → Prop) (t : ℕ) :
    ∃ Q : (A.iter R O t).Index → Prop, ∀ x y,
      Q ((A.iter R O t).log.atPair x y) ↔ P (A.log.atPair x y) := by
  induction t with
  | zero => exact ⟨P,fun _ _ => Iff.rfl⟩
  | succ t ih =>
    obtain ⟨Q,hQ⟩ := ih
    rw [iter]
    exact ⟨fun i => Q i.1.1,hQ⟩

end Stage

end PolylogExtractors.Comparison

end
