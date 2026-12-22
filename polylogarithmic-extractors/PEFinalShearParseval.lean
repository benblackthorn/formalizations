module

public import PEJointCellsRestore

public section
noncomputable section

/-! # Long reads with the opposite label as a key and a fresh final shear -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {n m N g e p s u k h H r : ℕ}
  {Y : Word s → Word m → Word g} {Q : Word g → Word n → Word N}
  {R : Word e → Word N → Word p}

theorem keyed (y : uniformError Y k r) (ym : k ≤ m)
    (q : uniformError Q h r) (qn : h ≤ n-g-r)
    (κ : Word g → Equiv.Perm (Word g)) (X : Word s → Word n → Word g)
    (B : Word s → Word g → Word m → Word N → ℝ)
    (b : ∀ a t u z, 0 ≤ B a t u z ∧ B a t u z ≤ 1) :
    (avg fun a => avg fun x => avg fun v =>
      B a (X a x) v (Q (κ (X a x) (Y a v)) x) - avg (B a (X a x) v)) ≤
        4*(1/(2:ℝ)^r) := by
  choose Z bound small e using fun a => snapshot q qn κ (X a) (B a) (b a)
  have t := test_signed y ym Z bound
  have hZ := Avg.le small
  refine le_trans ?_ (show (avg fun a => avg fun v => Z a (Y a v)) ≤ 4*(1/(2:ℝ)^r)
    from by linarith only [t,hZ])
  refine Avg.mono fun a => ?_
  rw [Avg.interchange]
  exact Avg.mono fun v => e a (Y a v) v

theorem tail_read (y : uniformError Y k r) (ym : k ≤ m)
    (q : uniformError Q h r) (qn : h ≤ n-g-r)
    (l : uniformError R H r) (ln : H ≤ N-u-r)
    (κ : Word g → Equiv.Perm (Word g)) (X : Word s → Word n → Word g)
    (A : Word n → Word m → Word u)
    (T : Word s → Word g → Word m → Word u → Word e → Word p → ℝ)
    (t : ∀ a c v i b z, 0 ≤ T a c v i b z ∧ T a c v i b z ≤ 1) :
    (avg fun a => avg fun b => avg fun x => avg fun v =>
      T a (X a x) v (A x v) b (R b (Q (κ (X a x) (Y a v)) x))) ≤
      (avg fun a => avg fun b => avg fun x => avg fun v =>
        avg (T a (X a x) v (A x v) b)) + 6*(1/(2:ℝ)^r) := by
  choose B bound rel using fun a c v => restore l ln (T a c v) (t a c v)
  have z := keyed y ym q qn κ X B bound
  apply sub_le_iff_le_add'.mp
  rw [← Avg.sub]
  refine le_trans ?_ (show (avg fun a => avg fun x => avg fun v =>
    B a (X a x) v (Q (κ (X a x) (Y a v)) x) - avg (B a (X a x) v)) +
    2*(1/(2:ℝ)^r) ≤ 6*(1/(2:ℝ)^r) from by linarith only [z])
  refine led fun a => ?_
  rw [rotate,rotate (fun b x v => avg (T a (X a x) v (A x v) b)),← Avg.sub]
  refine led fun x => ?_
  rw [← Avg.sub]
  exact led fun v => rel a (X a x) v (A x v) _

end PolylogExtractors.JointCells

end

/-! ## Read hypotheses on support indices -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {n m N g e d s u k h H r : ℕ}

/-- A seeded label and a second read indexed by a label and fresh seed. -/
structure Side (n s e g d : ℕ) where
  /-- First seeded read producing a g-bit label from the local input. -/
  label : Word s → Word n → Word g
  /-- Extract d further bits using the second seed and the supplied label. -/
  tail : Word e → Word g → Word n → Word d

namespace Side

/-- Label extraction and approximate tail uniformity given seeds, local label, observation and
opposite input. -/
@[expose] def Good (X : Side n s e g d) (u r : ℕ) : Prop :=
  (∃ k, k ≤ n-u-r ∧ uniformError X.label k r) ∧
  ∀ {m k : ℕ} {Y : Word s → Word m → Word g},
    uniformError Y k r → k ≤ m →
    ∀ (κ : Word g → Equiv.Perm (Word g)) (A : Word n → Word m → Word u)
      (T : Word s → Word g → Word m → Word u → Word e → Word d → ℝ),
    (∀ a c v i b z, 0 ≤ T a c v i b z ∧ T a c v i b z ≤ 1) →
    (avg fun a => avg fun b => avg fun x => avg fun v =>
      T a (X.label a x) v (A x v) b
        (X.tail b (κ (X.label a x) (Y a v)) x)) ≤
      (avg fun a => avg fun b => avg fun x => avg fun v =>
        avg (T a (X.label a x) v (A x v) b)) + 6*(1/(2:ℝ)^r)

theorem ready {X : Word s → Word n → Word g} {Q : Word g → Word n → Word N}
    {R : Word e → Word N → Word d}
    (l : uniformError X k r) (x : k ≤ n-u-r)
    (q : uniformError Q h r) (qn : h ≤ n-g-r)
    (b : uniformError R H r) (bn : H ≤ N-u-r) :
    Good ⟨X,fun a c z => R a (Q c z)⟩ u r :=
  ⟨⟨k,x,l⟩,fun y ym κ => tail_read y ym q qn b bn κ X⟩

theorem Good.first {X : Side n s e g d} (l : Good X u r)
    (A : Word n → Word m → Word u) (T : Word s → Word g → Word m → Word u → ℝ)
    (t : ∀ a x y i, 0 ≤ T a x y i ∧ T a x y i ≤ 1) :
    (avg fun a => avg fun x => avg fun y => T a (X.label a x) y (A x y)) ≤
    (avg fun a => avg fun x => avg fun y => avg fun c => T a c y (A x y)) +
      2*(1/(2:ℝ)^r) := by
  obtain ⟨k,hk,h⟩ := l.1
  rw [shift,shift (fun a x y => avg fun c => T a c y (A x y))]
  exact led fun y => test_tag h hk (fun x => A x y)
    (fun i a c => T a c y i) (fun i a c => t a c y i)

end Side
end PolylogExtractors.JointCells

end

/-! ## The two numerical maps, before and after substituting the short seed -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase}

/-- Request d seed bits tolerating H changes with error exponent 10Hd. -/
@[expose] def request (p : CellCase) (n d : ℕ) : Seed :=
  ⟨n, p.small/4, 10*p.H*d, d, p.H, p.ρ⟩

/-- Common margins on both numerical maps. -/
structure ReadPermit (p : CellCase) (n d g : ℕ) (G : Word n → Word d) : Prop where
  joint : (request p n d).joint G
  reserve : g + p.small/4 + 10*p.H*d + 1 ≤ p.small
  precision : 2*p.precision ≤ d
  levels : p.u+4 ≤ d
  cap : p.u+p.r ≤ p.small
  four : 4 ≤ p.H

/-- Pull the ambient label and tail maps back along a support embedding. -/
@[expose] def restrict {s g e d k n : ℕ}
    (L : Word s → Word n → Word g) (R : Word e → Word g → Word n → Word d)
    (X : Word k ↪ Word n) : Side k s e g d where
  label a x := L a (X x)
  tail b c x := R b c (X x)

/-- Pair extractor data with exact length, joint seed bounds and separate read guarantees. -/
structure PairBox (p : CellCase) where
  /-- Seed bits used to compute both initial labels. -/
  s : ℕ
  /-- Remaining seed bits used by both tail maps. -/
  e : ℕ
  /-- Bit width of each label supplied to the opposite tail map. -/
  g : ℕ
  /-- Number of tail bits extracted from the first input. -/
  a : ℕ
  /-- Number of tail bits extracted from the second input. -/
  b : ℕ
  /-- Joint seed computed from the concatenation of both n-bit inputs. -/
  G : Word (p.n+p.n) → Word (s+e)
  /-- Common seeded label map applied separately to the two inputs. -/
  L : Word s → Word p.n → Word g
  /-- Read the first input's tail using the second input's label. -/
  R : Word e → Word g → Word p.n → Word a
  /-- Read the second input's tail using the first input's label. -/
  S : Word e → Word g → Word p.n → Word b
  len : s+e+(g+(a+(g+b))) = p.length .pair p.r
  pay : ReadPermit p (p.n+p.n) (s+e) g G
  first : ∀ X : Word p.k₁ ↪ Word p.n, (restrict L R X).Good p.u (20*p.precision)
  second : ∀ Y : Word p.k₂ ↪ Word p.n, (restrict L S Y).Good p.u (20*p.precision)

/-- The sum map and its read guarantees, independent of the seed budget. -/
structure SumRead (p : CellCase) where
  /-- Seed bits selecting the additive label map for the sum. -/
  s : ℕ
  /-- Seed bits reserved for the final read of the sum. -/
  e : ℕ
  /-- Number of label bits retained alongside the seed and tail. -/
  g : ℕ
  /-- Number of output bits supplied by the additive tail map. -/
  a : ℕ
  /-- Derive both seed blocks from the n-bit sum alone. -/
  G : Word p.n → Word (s+e)
  /-- Seeded additive label whose value on the sum selects the tail map. -/
  L : Word s → Word p.n → Word g
  /-- Tail map additive in the sum for each fixed seed and label. -/
  R : Word e → Word g → Word p.n → Word a
  len : s+e+(g+a) = p.length .sum p.r
  first : ∀ X : Word p.k₁ ↪ Word p.n, (restrict L R X).Good p.u (20*p.precision)
  second : ∀ Y : Word p.k₂ ↪ Word p.n, uniformError (fun σ y => L σ (Y y)) (p.small/4)
    (20*p.precision)
  addL : ∀ σ x y, L σ (x+y) = L σ x + L σ y
  addR : ∀ τ c x y, R τ c (x+y) = R τ c x + R τ c y

/-- Sum read data together with the joint seed guarantee and required numerical margins. -/
structure SumBox (p : CellCase) extends SumRead p where
  pay : ReadPermit p p.n (s+e) g G

namespace PairBox

variable (q : PairBox p)

/-- Pack the prescribed seed, both labels and the two tails using opposite labels. -/
@[expose] def atKey (z : Word (q.s+q.e)) (x y : Word p.n) : Answer p .pair :=
  let σ := (Stagger.pieces q.s q.e z).1
  let τ := (Stagger.pieces q.s q.e z).2
  let c := q.L σ x
  let v := q.L σ y
  packPair q.len (z,v,c,q.S τ c y,q.R τ v x)

/-- Evaluate the pair construction at the seed derived from concatenated inputs. -/
@[expose] def run : Output p .pair :=
  fun w => q.atKey (q.G (Fin.append w.1 w.2)) w.1 w.2

end PairBox

namespace SumRead

variable (q : SumRead p)

/-- Pack the supplied seed, the sum's label and its corresponding tail. -/
@[expose] def atKey (z : Word (q.s+q.e)) (x : Word p.n) : Answer p .sum :=
  let σ := (Stagger.pieces q.s q.e z).1
  let τ := (Stagger.pieces q.s q.e z).2
  let c := q.L σ x
  packSum q.len (z,c,q.R τ c x)

/-- Evaluate the sum stored in the first coordinate, deriving the seed from that sum. -/
@[expose] def run : Output p .sum :=
  fun w => q.atKey (q.G w.1) w.1

end SumRead
end PolylogExtractors.JointCells

end

/-! ## Uniform register programs for the polynomial shear -/

section

namespace PolylogExtractors.Shear
open Tower Finset

variable {X : Type} {n L N p j i m : X → ℕ} {v : X → ℕ → ℕ}

theorem width_small (hL : Small n v L) : Small n v (fun x => width (L x)) :=
  ((Small.const 64).mul hL).qLevel.degree

private theorem power_program (h : Small n v (fun x => q (j x))) (hi : Small n v i)
    {τ : (x : X) → Word (deg (j x))} (ht : Program n v (fun x => number (τ x))) :
    Program n v (fun x => number (power (j x) (τ x) (i x))) := by
  have hc : Program n v (fun x => encoded ((bits (j x)).symm (τ x))) :=
    ht.agree fun _ => by simp [encoded]
  exact Program.powK h hc (hi.add (.const 1))

private theorem pair_program (hm : Small n v m)
    {a b : (x : X) → Word (m x)}
    (ha : Program n v (fun x => number (a x))) (hb : Program n v (fun x => number (b x))) :
    Program n v (fun x => (∑ t, a x t * b x t).val) := by
  apply Program.bitSum hm
  exact ((ha.ix m).bit (i := fun z => z.2) hm.index).bitTimes
    ((hb.ix m).bit (i := fun z => z.2) hm.index)

private theorem rows_program (hm : Small n v m) (hp : Small n v p)
    (u : (x : X) → Fin (p x) → Word (m x)) (w : (x : X) → Word (m x))
    (hu : Program (fun z : Steps p => n z.1) (Program.indexed v p)
      (fun z => number (u z.1 z.2))) (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number (fun i : Fin (p x) => ∑ t, u x i t * w x t)) :=
  Program.bits hp (a := fun x i => ∑ t, u x i t * w x t)
    (pair_program (hm.ix p) (a := fun z => u z.1 z.2) (b := fun z => w z.1) hu (hw.ix p))

private theorem transpose_program (h : Small n v (fun x => q (j x))) (hp : Small n v p)
    {τ w : (x : X) → Word (deg (j x))}
    (ht : Program n v (fun x => number (τ x))) (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number (transpose (j x) (p x) (τ x) (w x))) := by
  unfold transpose
  exact rows_program h.degree hp (fun x i => power (j x) (τ x) i.val) w
    (power_program (X := Steps p) (n := fun z => n z.1) (v := Program.indexed v p)
      (j := fun z => j z.1) (i := fun z => z.2.val) (h.ix p) hp.index
      (τ := fun z => τ z.1) (ht.ix p)) hw

theorem program {τ : (x : X) → Word (width (L x))} {w : (x : X) → Word (N x)}
    (hL : Small n v L) (hN : Small n v N) (hp : Small n v p)
    (ht : Program n v (fun x => number (τ x))) (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number (R (L x) (N x) (p x) (τ x) (w x))) := by
  let left := fun x => window (p x) 0 (w x)
  let right := fun x => window (width (L x)) (N x - width (L x)) (w x)
  let y := fun x => transpose (index (L x)) (p x) (τ x) (right x)
  have hleft : Program n v (fun x => number (left x)) := hw.extract hp (.const 0)
  have hright : Program n v (fun x => number (right x)) :=
    hw.extract (width_small hL) (hN.sub (width_small hL))
  have hy : Program n v (fun x => number (y x)) :=
    transpose_program (j := fun x => index (L x)) ((Small.const 64).mul hL).qLevel hp
      (τ := τ) (w := right) ht hright
  apply Program.bits hp
  exact ((hleft.ix p).bit (i := fun z => z.2) hp.index).bitPlus
    ((hy.ix p).bit (i := fun z => z.2) hp.index)

end PolylogExtractors.Shear

end

/-! ## The two pieces of a pulled-back character -/

section

namespace PolylogExtractors.Shear
open Tower Finset

variable {p r e : ℕ}

/-- Binary coordinates of the field sum ∑ᵢ aᵢτ^(i+1) in the pulled-back character. -/
@[expose] def mask (j : ℕ) (τ : Word (deg j)) (a : Word p) : Word (deg j) :=
  ∑ i, a i • power j τ i.val

/-- Pad the unused input coordinates with zeros. -/
@[expose] def gather (p r e : ℕ) (u : Word p × Word e) : Word (p+r+e) :=
  Fin.append (Fin.append u.1 (0 : Word r)) u.2

theorem gather_inj (p r e : ℕ) : Function.Injective (gather p r e) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ : (Fin.append a (0 : Word r),b) = (Fin.append c (0 : Word r),d) :=
    (Fin.appendEquiv (p+r) e).injective h
  have h₂ : (a,(0 : Word r)) = (c,(0 : Word r)) :=
    (Fin.appendEquiv p r).injective (congrArg Prod.fst h₁)
  exact Prod.ext (Prod.mk.inj h₂).1 (Prod.mk.inj h₁).2

/-- The binary pairing on the coordinates used by the shear. -/
@[expose] def scalar (a x : Word p) := Pivot.dot a x

theorem scalar_add (a x y : Word p) :
    scalar a (x+y) = scalar a x + scalar a y := Pivot.add a x y

theorem scalar_transpose (j : ℕ) (τ x : Word (deg j)) (a : Word p) :
    scalar a (transpose j p τ x) = scalar (mask j τ a) x := by
  have h (t : Fin (deg j)) : mask j τ a t = ∑ i, a i * power j τ i.val t :=
    Finset.sum_apply t univ (fun i => a i • power j τ i.val)
  simp only [scalar,Pivot.dot,transpose,h,mul_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

end PolylogExtractors.Shear

end

/-! ## The shear sends a nonzero output character to a binary polynomial graph -/

section

namespace PolylogExtractors.Shear
open Tower Finset

theorem scalar_gather {p r e : ℕ} (a : Word p) (b : Word e) (x : Word (p+r+e)) :
    scalar (gather p r e (a,b)) x =
      scalar a (window p 0 x) + scalar b (window e (p+r) x) := by
  unfold scalar Pivot.dot gather
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun t _ => ?_)
  · rw [window, zero_add]
    exact congrArg (a i * ·) (Window.get x ((i.castAdd r).castAdd e)).symm
  · exact congrArg (b t * ·) (Window.get x (t.natAdd (p+r))).symm

theorem pull (L p r : ℕ) (τ : Word (width L)) (a : Word p)
    (x : Word (p+r+width L)) :
    phase a (R L (p+r+width L) p τ x) =
      phase (gather p r (width L) (a,mask (index L) τ a)) x := by
  apply congrArg (fun z : ZMod 2 => sign (z = 0))
  change scalar a (R L (p+r+width L) p τ x) =
    scalar (gather p r (width L) (a,mask (index L) τ a)) x
  rw [R, Nat.add_sub_cancel, scalar_add, scalar_transpose, scalar_gather]

end PolylogExtractors.Shear

end

/-! ## Total squared bias of a binary source -/

section

namespace PolylogExtractors.Shear
open Finset

variable {n k : ℕ}

/-- Unnormalized Walsh coefficient of f at the binary frequency a. -/
@[expose] def bias (f : Word n → ℝ) (a : Word n) : ℝ :=
  ∑ x, f x * phase a x

theorem uniform_orth {a : Word n} (ha : a ≠ 0) : ∑ x, phase a x = 0 := by
  rw [Fourier.sum_word, ite_eq_right ha]

theorem parseval (f : Word n → ℝ) :
    ∑ a, (bias f a)^2 = (2:ℝ)^n * ∑ x, f x ^ 2 := by
  have h (a : Word n) : (bias f a)^2 =
      ∑ x, ∑ y, f x * f y * (phase a x * phase a y) := by
    rw [bias,sq,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, Fourier.orth, TV.card_real, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [sq, mul_comm]

theorem energy_cap {μ : Word n → ℝ} (h : Source μ k) :
    ∑ a, (bias μ a)^2 ≤ (2:ℝ)^n * (1/2^k) := by
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ x, μ x * (1/2^k) :=
      sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (h.2.2 x) (h.1 x)
    _ = _ := by rw [← sum_mul,h.2.1,one_mul]

end PolylogExtractors.Shear

end
